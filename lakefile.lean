import Lake
open Lake DSL System

/-!
Lake build. It fetches the same pinned HACL* distribution as `MODULE.bazel`,
compiles the portable C units listed in `third_party/hacl/hacl.BUILD` and the
two FFI shims with the system C compiler (`cc`), and links them as an
`extern_lib`. So `lake build` works stand-alone and when this package is a Lake
dependency. Needs `curl`, `tar`, `sha256sum` (or `shasum`) and `cc` on `PATH`.

Bazel builds the same sources and also runs the assurance audits
(`lean_assurance_test`), which Lake does not.
-/

package «tls13-lean» where
  -- `backward.do.legacy`: many proofs walk the term that `do` notation
  -- elaborates to. Lean v4.36.0 defaults to a new `do` elaborator; the legacy
  -- one is what the nightly pinned for Bazel uses, and what the proofs follow.
  leanOptions := #[⟨`experimental.module, true⟩, ⟨`backward.do.legacy, true⟩]

/-! ## HACL* -/

/-- The hacl-star commit and archive hash pinned in `MODULE.bazel`. -/
def haclRev : String := "504c2987452f87fe44bce9b9f12e19d6e051761f"
def haclSha256 : String := "e32f7add802f44e12c3f347824ddfd074abfe5cd5ccb291a942786a8c36af52c"

/-- The translation units of `third_party/hacl/hacl.BUILD`. -/
def haclSources : Array String := #[
  "Hacl_Hash_SHA2", "Hacl_HMAC", "Hacl_HKDF", "Hacl_Curve25519_51",
  "Hacl_Ed25519", "Hacl_P256", "Hacl_AEAD_Chacha20Poly1305", "Hacl_Chacha20",
  "Hacl_MAC_Poly1305",
  -- The hash family pulled in by `Hacl_HMAC`'s agile core.
  "Hacl_Hash_Blake2b", "Hacl_Hash_Blake2s", "Hacl_Hash_MD5", "Hacl_Hash_SHA1",
  "Hacl_Hash_SHA3", "Lib_Memzero0"]

def sha256Of (file : FilePath) : LogIO String := do
  let out ← captureProc? { cmd := "sha256sum", args := #[file.toString] }
  let out ← match out with
    | some out => pure out
    | none => captureProc { cmd := "shasum", args := #["-a", "256", file.toString] }
  return (out.splitOn " ").headD ""

/-- Download the pinned hacl-star archive, check its SHA-256, and unpack
`dist/gcc-compatible` and `dist/karamel` into the build directory. Returns
the unpacked `dist` directory. -/
target haclDist pkg : FilePath := Job.async do
  let root := pkg.buildDir / "hacl"
  let dist := root / s!"dist-{haclRev}"
  let stamp := dist / ".complete"
  addPureTrace haclSha256 "haclSha256"
  unless (← stamp.pathExists) do
    let archive := root / s!"hacl-star-{haclRev}.tar.gz"
    IO.FS.createDirAll root
    logInfo s!"downloading hacl-star {haclRev}"
    download s!"https://github.com/hacl-star/hacl-star/archive/{haclRev}.tar.gz" archive
    let got ← sha256Of archive
    unless got == haclSha256 do
      IO.FS.removeFile archive
      error s!"hacl-star archive SHA-256 is {got}, expected {haclSha256}"
    if (← dist.pathExists) then IO.FS.removeDirAll dist
    IO.FS.createDirAll dist
    proc (quiet := true) {
      cmd := "tar"
      args := #["-xzf", archive.toString, "-C", dist.toString, "--strip-components=2",
        s!"hacl-star-{haclRev}/dist/gcc-compatible", s!"hacl-star-{haclRev}/dist/karamel"]
    }
    IO.FS.removeFile archive
    IO.FS.writeFile stamp haclSha256
  return dist

def haclIncludeArgs (dist : FilePath) : Array String :=
  #["-I", (dist / "gcc-compatible").toString,
    "-I", (dist / "karamel" / "include").toString,
    "-I", (dist / "karamel" / "krmllib" / "dist" / "minimal").toString]

/-- The flags of `hacl.BUILD`'s `copts`, plus position-independent code. -/
def cFlags : Array String :=
  #["-O2", "-fPIC", "-Wno-unused-parameter", "-Wno-unused-but-set-variable"]

extern_lib haclstar pkg := do
  let distJob ← haclDist.fetch
  let leanInclude ← getLeanIncludeDir
  let haclObjs ← haclSources.mapM fun name =>
    distJob.bindM fun dist => do
      let src ← inputTextFile (dist / "gcc-compatible" / s!"{name}.c")
      buildO (pkg.buildDir / "hacl" / "obj" / s!"{name}.o") src
        (haclIncludeArgs dist) cFlags
  let shimObjs ← #["hacl_shim", "signature_shim"].mapM fun name =>
    distJob.bindM fun dist => do
      let src ← inputTextFile (pkg.dir / "HaclStar" / "shim" / s!"{name}.c")
      buildO (pkg.buildDir / "shim" / s!"{name}.o") src
        (haclIncludeArgs dist ++ #["-I", leanInclude.toString]) (cFlags ++ #["-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "haclstar") (haclObjs ++ shimObjs)

/-! ## Lean libraries -/

lean_lib «HaclStar» where
  roots := #[
    `HaclStar.Aead,
    `HaclStar.Curve25519,
    `HaclStar.Hex,
    `HaclStar.Hkdf,
    `HaclStar.Hmac,
    `HaclStar.P256,
    `HaclStar.Sha256,
    `HaclStar.Signature,
  ]

lean_lib «TLS13» where
  roots := #[
    `TLS13.AesGcm,
    `TLS13.KeySchedule,
    `TLS13.KeySchedule.Hash,
    `TLS13.KeySchedule.Refinement,
    `TLS13.KeySchedule.Spec,
    `TLS13.X509,
  ]

@[default_target]
lean_lib «Tls» where
  roots := #[
    `Tls.Record,
    `Tls.Record.Laws,
    `Tls.Handshake,
    `Tls.Identity,
    `Tls.Client,
    `Tls.Client.Laws,
    `Tls.Server,
    `Tls.Server.Laws,
  ]

/-! ## Tests

Each test is its own executable, as in `Test/BUILD.bazel`. They read
`Test/Fixtures/...` relative to the working directory, so run them from the
package root: `lake test` builds and runs all of them. -/

lean_exe «aes-gcm-test» where root := `Test.AesGcmTest
lean_exe «sha384-kat-test» where root := `Test.Sha384Kat
lean_exe «exporter-test» where root := `Test.ExporterTest
lean_exe «tls-client-hrr-test» where root := `Test.TlsClientHrrTest
lean_exe «tls-server-suite-test» where root := `Test.TlsServerSuiteTest
lean_exe «hacl-kat-test» where root := `Test.HaclKat
lean_exe «tls-handshake-test» where root := `Test.TlsHandshakeTest
lean_exe «tls-record-test» where root := `Test.TlsRecordTest
lean_exe «tls-server-interop-test» where root := `Test.TlsServerInteropTest
lean_exe «workload-identity-test» where root := `Test.WorkloadIdentityTest
lean_exe «x509-certificate-test» where root := `Test.X509CertificateTest
lean_exe «x509-chain-test» where root := `Test.X509ChainTest
lean_exe «x509-channel-binding-test» where root := `Test.X509ChannelBindingTest
lean_exe «x509-der-test» where root := `Test.X509DerTest
lean_exe «x509-hostname-test» where root := `Test.X509HostnameTest
lean_exe «x509-signature-test» where root := `Test.X509SignatureTest

/-- The one-shot loopback server used by `Test/interop/external_interop_test.sh`.
Not part of `lake test`. -/
lean_exe «tls-external-server» where root := `Test.TlsExternalServer

/-- `tls13-s7probe HOST PORT [--sha256]`: an S7CommPlus TLS session to a Siemens
S7-1200/1500 PLC over ISO-on-TCP, through this package's client. Not part of
`lake test`. -/
lean_exe «tls13-s7probe» where root := `Tools.S7Probe

/-- A one-shot TLS client for manual checks against an external server, such as
`openssl s_server`. Not part of `lake test`. -/
lean_exe «tls-external-client» where root := `Test.TlsExternalClient

def testExes : Array String := #[
  "aes-gcm-test", "sha384-kat-test", "exporter-test", "tls-client-hrr-test", "tls-server-suite-test",
  "hacl-kat-test", "tls-handshake-test", "tls-record-test",
  "tls-server-interop-test", "workload-identity-test", "x509-certificate-test",
  "x509-chain-test", "x509-channel-binding-test", "x509-der-test",
  "x509-hostname-test", "x509-signature-test"]

/-- Build every test executable, then run each from the package root. -/
@[test_driver]
script test do
  let lake ← getLake
  let pkgDir := (← getRootPackage).dir
  let build ← IO.Process.spawn {
    cmd := lake.toString, args := #["build"] ++ testExes, cwd := pkgDir }
  unless (← build.wait) == 0 do
    return 1
  let mut failed := #[]
  for exe in testExes do
    IO.println s!"== {exe}"
    let child ← IO.Process.spawn {
      cmd := lake.toString, args := #["exe", exe], cwd := pkgDir }
    unless (← child.wait) == 0 do
      failed := failed.push exe
  if failed.isEmpty then
    IO.println s!"all {testExes.size} test executables passed"
    return 0
  IO.eprintln s!"failed: {failed}"
  return 1
