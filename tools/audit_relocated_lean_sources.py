"""Verify an original pinned Lean source whose reviewed subject path relocated.

This helper verifies historical byte identity at an explicitly pinned original
source snapshot separately from the actual current mapped source. It accepts
only exact per-file preservation mappings, independently reads the original
retained snapshot, and requires the new source to differ only by mapped import
tokens. It does not claim that the relocated source was compiled or replayed.
"""
import hashlib
import json
import os
from pathlib import PurePosixPath
import re
import subprocess

SUPPORTED_ROLES = frozenset({
    "canonical-dependency-comparison", "canonical-positive-source",
    "canonical-intake-source", "intake-source", "source", "file",
    "additive-compatibility-map",
})
IMPORT = re.compile(r"^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)", re.M)
DIGEST40 = re.compile(r"[0-9a-f]{40}")
DIGEST64 = re.compile(r"[0-9a-f]{64}")
SOURCE_PATH = re.compile(r"lean/P196/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean")


def identity(raw):
    return (hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            hashlib.sha256(raw).hexdigest(), len(raw))


def retained_manifest_path(path, current):
    """Exact old location of the one reviewed U5 publication manifest."""
    if path == 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/manifest.json':
        require(identity(current)[1] == 'e0fe0f23355d4044b7e61b2a584b50b8526fffc2e33bf71f224dd3f53fbcdf63', 'Original U5 publication manifest changed')
        return 'calculation/new_structures/U5Interface/search_records/manifest.json'
    return path


def require(ok, message):
    if not ok:
        raise ValueError(message)


# Two original generic files-map manifests predate source relocation. Their
# recorded source commits are exact, but the old generic dispatcher omitted them.
# Bind only the exact immutable manifest identities and 14 reviewed N228 rows.
D64B_CLOSING_SOURCE_PINS = {'research/checkpoints/d64b-accepted85-86-main-20261223/source_manifest.json': {'declared_field': 'source_commit',
                                                                                'manifest_git': '386903ab28888a908b1b0184de911b9bceeae750',
                                                                                'manifest_sha256': 'fbc2f3c9cd265ff93d30a443322e56528fffea5bead78071b32c3b74b184fcdf',
                                                                                'pin': '69597806ce3fc2e9a756762ed30cbf433ec925f8',
                                                                                'rows': {'lean/P196/N228ClosingPrefix/Core.lean': ('03854646252b204155ed657660846170131c9c04',
                                                                                                                                   '2f7fdbe09450b5e9f2c0edfc8e4ee807117acca3e6f0de4c0702ae748fd8c740',
                                                                                                                                   6274),
                                                                                         'lean/P196/N228ClosingPrefix174/Core.lean': ('dd6d15dc1457eaa8df57bd84f0824d5b6408121f',
                                                                                                                                      '84bcc89fde9755239f40abd534dcad388c856c47b1f93f612d2bc3a91e8f7a76',
                                                                                                                                      7618),
                                                                                         'lean/P196/N228ClosingPrefix174/FifthEven.lean': ('c9aa9c2cf8654b0da1619477cf07fa7bef8f5122',
                                                                                                                                           '1913d58d8bdf1b751cf4817b4d7de2dbe8429421cdc40f533ce188029e02cb6b',
                                                                                                                                           9739),
                                                                                         'lean/P196/N228ClosingPrefix174/First228.lean': ('b9ef31a2a45cb31a6f8ff8c8d4e59989e64efa20',
                                                                                                                                          'e6cf59cb093f7771660f8370f405ac5efaf133d9b19ea17caf1261302f64e317',
                                                                                                                                          1765),
                                                                                         'lean/P196/N228ClosingPrefix174/OddNext.lean': ('a22ca7cc87072bb2445f6955a23c21287c9de5d6',
                                                                                                                                         'ba8459b0b0e049675de4fd7f7ce15386abafec594284c8b2ba51c410c51de7ac',
                                                                                                                                         7649),
                                                                                         'lean/P196/N228ClosingPrefix174/OddStrict.lean': ('c5f490cccd9c0f7fabd2a350d08cb4e3fbfd9fe3',
                                                                                                                                           '8ab4c63d6d55068b920677124a889d1d36946cec646d80c828358e1d4fc64dbe',
                                                                                                                                           11314)}},
 'research/checkpoints/d64b-whole5-twelve856-main-20261223/source_manifest.json': {'declared_field': 'accepted_source_commits',
                                                                                   'manifest_git': '68c520bc6c7f947ffa89d720838866c420838df6',
                                                                                   'manifest_sha256': 'bafa2cdf924dd6b79f03185568f7ae7f54f049e4c8c6ce68a472af7a91ed86c3',
                                                                                   'pin': 'f6292af46d19409f28e9e3510fef2086f70aa4b3',
                                                                                   'rows': {'lean/P196/N228ClosingPrefix/Core.lean': ('03854646252b204155ed657660846170131c9c04',
                                                                                                                                      '2f7fdbe09450b5e9f2c0edfc8e4ee807117acca3e6f0de4c0702ae748fd8c740',
                                                                                                                                      6274),
                                                                                            'lean/P196/N228ClosingPrefix174/Core.lean': ('dd6d15dc1457eaa8df57bd84f0824d5b6408121f',
                                                                                                                                         '84bcc89fde9755239f40abd534dcad388c856c47b1f93f612d2bc3a91e8f7a76',
                                                                                                                                         7618),
                                                                                            'lean/P196/N228ClosingPrefix174/FifthEven.lean': ('c9aa9c2cf8654b0da1619477cf07fa7bef8f5122',
                                                                                                                                              '1913d58d8bdf1b751cf4817b4d7de2dbe8429421cdc40f533ce188029e02cb6b',
                                                                                                                                              9739),
                                                                                            'lean/P196/N228ClosingPrefix174/First228.lean': ('b9ef31a2a45cb31a6f8ff8c8d4e59989e64efa20',
                                                                                                                                             'e6cf59cb093f7771660f8370f405ac5efaf133d9b19ea17caf1261302f64e317',
                                                                                                                                             1765),
                                                                                            'lean/P196/N228ClosingPrefix174/FiveResidual.lean': ('ef73aa7c54d2dbe4cb1d98ef0c6b2e507d3cc530',
                                                                                                                                                 '22fc88d7b40b9d2aeb0de86da35f9a2915032aad70d02905949cf8f20907d2a0',
                                                                                                                                                 3936),
                                                                                            'lean/P196/N228ClosingPrefix174/OddNext.lean': ('a22ca7cc87072bb2445f6955a23c21287c9de5d6',
                                                                                                                                            'ba8459b0b0e049675de4fd7f7ce15386abafec594284c8b2ba51c410c51de7ac',
                                                                                                                                            7649),
                                                                                            'lean/P196/N228ClosingPrefix174/OddStrict.lean': ('c5f490cccd9c0f7fabd2a350d08cb4e3fbfd9fe3',
                                                                                                                                              '8ab4c63d6d55068b920677124a889d1d36946cec646d80c828358e1d4fc64dbe',
                                                                                                                                              11314),
                                                                                            'lean/P196/N228ClosingPrefix174/StrictEven.lean': ('f2d6d218780fb74732e4bfe5d21cf29c1c03da3f',
                                                                                                                                               '3df6c809184f0cb461423b5b748c9abdc6fd4de84dbb34e84ab02c0750ff4a70',
                                                                                                                                               9722)}}}


def d64b_closing_source_pin(manifest, target, raw):
    record = D64B_CLOSING_SOURCE_PINS.get(manifest)
    if record is None or target not in record["rows"]:
        return None
    require(identity(raw)[:2] == (record["manifest_git"], record["manifest_sha256"]),
            "Original d64b closing source manifest identity differs")
    data = json.loads(raw)
    pin = record["pin"]
    declaration = data.get(record["declared_field"])
    require(declaration == pin if isinstance(declaration, str) else
            isinstance(declaration, list) and pin in declaration,
            "Original d64b source commit declaration differs")
    row = data["files"][target]
    require((row["git_blob"], row["sha256"], row["bytes"]) == record["rows"][target],
            "Original d64b closing source digest row differs")
    return pin

def eligible_path(p):
    return isinstance(p,str) and SOURCE_PATH.fullmatch(p) is not None


def module(p):
    return p.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def digest(value, pattern):
    return isinstance(value,str) and pattern.fullmatch(value) is not None


def exact_mapping(ledger, old_path):
    rows=ledger["path_mappings"]
    require(isinstance(rows,list) and all(isinstance(r,dict) for r in rows),
            "Malformed preservation mapping ledger")
    matches=[r for r in rows if isinstance(r.get("original_prefix"),str)
             and old_path.startswith(r["original_prefix"])]
    if not matches:
        return None
    require(len(matches)==1 and matches[0]["original_prefix"]==old_path,
            "Missing exact per-file historical Lean mapping or ambiguous prefix")
    m=matches[0]
    require(eligible_path(m.get("current_prefix")) and m["current_prefix"]!=old_path
            and digest(m.get("retained_snapshot"),DIGEST40)
            and digest(m.get("retained_git_blob"),DIGEST40)
            and digest(m.get("retained_sha256"),DIGEST64)
            and digest(m.get("current_sha256"),DIGEST64)
            and isinstance(m.get("reason"),str) and bool(m["reason"].strip()),
            "Historical Lean mapping must contain exact old snapshot, Git/SHA and reviewed current SHA")
    destinations=[x for x in rows if x.get("current_prefix")==m["current_prefix"]]
    require(len(destinations)==1,"Multiple historical sources mapped to current Lean file")
    return m


def module_mapping(ledger):
    """Only exact Lean file-to-file path rows can change import module tokens."""
    rows=ledger["path_mappings"]
    result={}
    for r in rows:
        old=r.get("original_prefix");new=r.get("current_prefix")
        if eligible_path(old) and eligible_path(new):
            require(old!=new and module(old) not in result,"Duplicate/identity Lean module relocation")
            result[module(old)]=module(new)
    require(len(set(result.values()))==len(result),"Duplicate current Lean import destination")
    return result


def mask(src):
    """Position-preserving comment/string mask; repo's import grammar is line-based."""
    out=list(src);i=0;n=len(src);depth=0
    while i<n:
        if depth:
            if src.startswith("/-",i):
                out[i:i+2]="  ";depth+=1;i+=2
            elif src.startswith("-/",i):
                out[i:i+2]="  ";depth-=1;i+=2
            else:
                if src[i]!="\n":out[i]=" "
                i+=1
        elif src.startswith("/-",i):
            out[i:i+2]="  ";depth=1;i+=2
        elif src.startswith("--",i):
            j=src.find("\n",i);j=n if j<0 else j
            out[i:j]=" "*(j-i);i=j
        elif src[i]=='"':
            j=i+1
            while j<n:
                if src[j]=="\\":j+=2
                elif src[j]=='"':j+=1;break
                else:j+=1
            j=min(j,n)
            for k in range(i,j):
                if src[k]!="\n":out[k]=" "
            i=j
        else:i+=1
    require(depth==0,"Unclosed Lean source comment")
    return "".join(out)


def rewrite_imports(raw,mapping):
    src=raw.decode("utf-8")
    if not mapping:return raw
    pat=re.compile(r"(?<![A-Za-z0-9_'])("+
                   "|".join(map(re.escape,sorted(mapping,key=len,reverse=True)))+
                   r")(?![A-Za-z0-9_'.])")
    edits=[]
    for m in IMPORT.finditer(mask(src)):
        for q in pat.finditer(m.group(1)):
            edits.append((m.start(1)+q.start(),m.start(1)+q.end(),mapping[q.group(0)]))
    for a,b,replacement in reversed(edits):src=src[:a]+replacement+src[b:]
    return src.encode("utf-8")


def rewrite_reviewed_source(raw, ledger, mapping):
    """Import tokens plus exact recorded Lean.mkPrivateNameCore provider rebindings."""
    modules=module_mapping(ledger)
    out=rewrite_imports(raw,modules)
    seen=set()
    for item in mapping.get("private_module_rebindings", []):
        old=item["provider_old"]; new=item["provider_new"]
        decl=item["unchanged_user_declaration"]
        require(item["consumer_old_path"] in {mapping["original_prefix"],mapping["current_prefix"]}
                and item["consumer_new_path"]==mapping["current_prefix"]
                and modules.get(old)==new
                and isinstance(decl,str) and re.fullmatch(r"[A-Za-z0-9_'.]+",decl)
                and (old,decl) not in seen,
                "Invalid exact private-name provider relocation receipt")
        seen.add((old,decl))
        token=re.compile(rb'(Lean\.mkPrivateNameCore[ \t]+`)' + re.escape(old.encode()) +
                         rb'([ \t\r\n]+`' + re.escape(decl.encode()) + rb')(?![A-Za-z0-9_\'.])')
        out,count=token.subn(lambda hit:hit[1]+new.encode()+hit[2],out)
        require(count==1,"Private provider rebinding does not match exactly one retained declaration")
    return out


def validate_payloads(*,old_path,expected,expected_bytes,expected_git_blob,
                      pinned_raw,retained_raw,current_raw,ledger):
    """Validate both independent historical snapshots and the exact mapped bytes."""
    mapping=exact_mapping(ledger,old_path)
    require(mapping is not None,"No reviewed per-file mapping")
    old_id=identity(pinned_raw)
    require((digest(expected,DIGEST64) or digest(expected_git_blob,DIGEST40))
            and (expected is None or digest(expected,DIGEST64) and old_id[1]==expected)
            and (expected_bytes is None or type(expected_bytes) is int and expected_bytes>=0 and old_id[2]==expected_bytes)
            and (expected_git_blob is None or digest(expected_git_blob,DIGEST40) and old_id[0]==expected_git_blob),
            "Original gate snapshot does not match declared source identity")
    retained_id=identity(retained_raw)
    current_id=identity(current_raw)
    require(retained_id[:2]==(mapping["retained_git_blob"],mapping["retained_sha256"]),
            "Exact retained pre-migration source differs from preservation receipt")
    require(current_id[1]==mapping["current_sha256"],
            "Current renamed source differs from preservation receipt")
    require(rewrite_reviewed_source(retained_raw,ledger,mapping)==current_raw,
            "Relocated source differs outside exact mapped Lean import/private-provider tokens")
    return {"mapping":mapping,"original_identity":old_id,
            "retained_identity":retained_id,"current_identity":current_id}


def safe_repo_path(path):
    return (isinstance(path,str) and bool(path) and "\\" not in path
            and "\0" not in path and not PurePosixPath(path).is_absolute()
            and PurePosixPath(path).as_posix()==path
            and all(part not in {".", "..", ".git"} for part in PurePosixPath(path).parts)
            and re.fullmatch(r"[A-Za-z0-9_./-]+",path) is not None)


def git_blob_at(root,snapshot,path):
    require(digest(snapshot,DIGEST40) and safe_repo_path(path),"Unsafe historical Git source request")
    env=os.environ|{"GIT_NO_LAZY_FETCH":"1","GIT_TERMINAL_PROMPT":"0"}
    tree=subprocess.run(["git","--no-replace-objects","ls-tree","-z",snapshot,"--",path],
                        cwd=root,capture_output=True,env=env)
    require(tree.returncode==0,"Fetch exact historical source commit "+snapshot)
    entries=tree.stdout.split(b"\0")
    require(len(entries)==2 and not entries[1],"Exact historical Lean source path unavailable")
    info,actual_path=entries[0].split(b"\t",1)
    mode,kind,blob=info.decode("ascii").split()
    require(actual_path.decode("utf-8")==path and kind=="blob" and mode in {"100644","100755"}
            and digest(blob,DIGEST40),"Historical source is not an exact regular Git blob")
    saved=subprocess.run(["git","--no-replace-objects","show",snapshot+":"+path],cwd=root,capture_output=True,env=env)
    require(saved.returncode==0 and identity(saved.stdout)[0]==blob,
            "Historical Git blob unavailable or identity differs; fetch exact snapshot "+snapshot)
    return saved.stdout


# Two exceptional W20 bindings are deliberately exact and limited.
PRECOMPILE_MANIFEST="reports/research/W20Joint44/precompile-manifest.json"
PRECOMPILE_MANIFEST_GIT="1bfc1f130ae5b3137b3264806f2688c7113a5521"
PRECOMPILE_MANIFEST_SHA="8c0e98af1ebb724ea2e20665475e4e69eaadbe9af6693b8f80e528ecf9ced0ea"
PRECOMPILE_SOURCE="lean/P196/W20ScalarT240/Row239JointCertificate.lean"
PRECOMPILE_SOURCE_GIT="6f9e39f237ca71432853aefba85eacc2570cf252"
PRECOMPILE_SOURCE_SHA="5177da896be6fa9c81edad408af8f884367ae3035cb428922c4087939d3a8130"
PRECOMPILE_SOURCE_COMMIT="9190b7f5aa576c62b5fc0fba87765f5c25bb9dce"

DEPENDENCY_MANIFEST="research/checkpoints/494839-w20-support/manifest.json"
DEPENDENCY_MANIFEST_GIT="f92ca7cc772b5c304f98e9a0a6272ade911d130f"
DEPENDENCY_SOURCE="lean/P196/W20ScalarT240/PhaseCharge.lean"


def matches_identity(raw, expected, expected_bytes, expected_git_blob):
    g,h,n=identity(raw)
    return ((expected is None or digest(expected,DIGEST64) and h==expected)
            and (expected_git_blob is None or digest(expected_git_blob,DIGEST40) and g==expected_git_blob)
            and (expected_bytes is None or type(expected_bytes) is int and expected_bytes>=0 and n==expected_bytes))


class RelocatedLeanAudit:
    """An audit-run-scoped resolver, never a general missing-path override.

    A canonical preservation mapping must be exact and independently bound to
    its retained regular Git source, old immutable manifest and actual current
    regular source whose bytes differ only in mapped import tokens. In the
    unversioned case the same immutable tree supplies both original manifest
    and original source. A differing declared historical digest additionally
    requires the manifest's exact original pinned source. No proof promotion.
    """
    def __init__(self, root):
        self.root=root
        self._ledger=None
        self._git={}
        self._ancestry=set()

    def source(self, snapshot, path):
        key=(snapshot,path)
        if key not in self._git:
            self._git[key]=git_blob_at(self.root,snapshot,path)
        return self._git[key]

    def retained_ancestor(self,snapshot):
        if snapshot not in self._ancestry:
            env=os.environ|{"GIT_NO_LAZY_FETCH":"1","GIT_TERMINAL_PROMPT":"0"}
            result=subprocess.run(["git","--no-replace-objects","merge-base","--is-ancestor",snapshot,"HEAD"],
                                  cwd=self.root,capture_output=True,env=env)
            require(result.returncode==0,"Retained snapshot is not a verified ancestor of this audit HEAD: "+snapshot)
            self._ancestry.add(snapshot)

    def current_file(self,path):
        p=self.root/path
        require(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(self.root.resolve()),
                "Current reviewed file missing or unsafe: "+path)
        return p.read_bytes()

    def inspect(self,manifest,target,expected,expected_bytes,snapshot,role,expected_git_blob,historical=None):
        if (not eligible_path(target) or (self.root/target).exists() or (self.root/target).is_symlink()
                or not safe_repo_path(manifest) or not manifest.endswith(".json")):
            return None
        special_precompile=(manifest,target,role)==(PRECOMPILE_MANIFEST,PRECOMPILE_SOURCE,"generated-source")
        special_dependency=(manifest,target,role)==(DEPENDENCY_MANIFEST,DEPENDENCY_SOURCE,"current-dependency-path")
        if (role not in SUPPORTED_ROLES and not special_precompile and not special_dependency
                and not (isinstance(role,str) and role.startswith("named-source:"))):
            return None
        if not special_dependency and not (digest(expected,DIGEST64) or digest(expected_git_blob,DIGEST40)):
            return None
        row={"manifest":manifest,"declared_path":historical or target,"role":role}
        if expected is not None:row["expected_sha256"]=expected
        if expected_bytes is not None:row["expected_bytes"]=expected_bytes
        if expected_git_blob is not None:row["expected_git_blob_sha1"]=expected_git_blob
        try:
            if self._ledger is None:
                self._ledger=json.loads(self.current_file("docs/audit/preservation_changes.json"))
            ledger=self._ledger
            mapping=exact_mapping(ledger,target)
            if mapping is None:return None
            new=mapping["current_prefix"]
            row["resolved_path"]=new
            retained=mapping["retained_snapshot"]
            self.retained_ancestor(retained)
            manifest_raw=self.current_file(manifest)
            original_manifest=self.source(retained,retained_manifest_path(manifest,manifest_raw))
            require(manifest_raw==original_manifest,
                    "Original manifest absent or differs at exact retained pre-relocation snapshot")
            mi=identity(original_manifest)
            retained_raw=self.source(retained,target)
            current_raw=self.current_file(new)
            # Preserve earlier gate semantics: when a historical fingerprint
            # still matches the old bytes, verify those exact bytes retained in
            # Git, without claiming to have read an arbitrary earlier commit.
            # If the old bytes differ, the named original snapshot is required.
            pinned=retained
            pinned_raw=retained_raw
            check_expected=expected
            check_git=expected_git_blob
            if snapshot is not None:
                require(digest(snapshot,DIGEST40),"Invalid declared historical source commit")
                row["declared_source_commit"]=snapshot
            if special_precompile:
                require(mi[:2]==(PRECOMPILE_MANIFEST_GIT,PRECOMPILE_MANIFEST_SHA)
                        and expected==PRECOMPILE_SOURCE_SHA
                        and (expected_git_blob is None or expected_git_blob==PRECOMPILE_SOURCE_GIT),
                        "Original W20 precompile manifest or source fingerprint differs")
                pinned=PRECOMPILE_SOURCE_COMMIT
                pinned_raw=self.source(pinned,target)
                check_git=PRECOMPILE_SOURCE_GIT
            elif special_dependency:
                require(mi[0]==DEPENDENCY_MANIFEST_GIT and expected is None
                        and expected_git_blob is None and expected_bytes is None,
                        "Original W20 current-dependency-path contract differs")
                # This exact old manifest only declared a current path, not a
                # source hash. Verify the reviewed relocated dependency bytes,
                # without representing the old path check as a historical
                # compilation or original expected digest.
                check_expected=identity(retained_raw)[1]
            elif not matches_identity(retained_raw,expected,expected_bytes,expected_git_blob):
                require(digest(snapshot,DIGEST40),"Original source differs; exact declared snapshot required")
                pinned=snapshot
                pinned_raw=self.source(pinned,target)
            evidence=validate_payloads(old_path=target,expected=check_expected,expected_bytes=expected_bytes,
                                       expected_git_blob=check_git,pinned_raw=pinned_raw,
                                       retained_raw=retained_raw,current_raw=current_raw,ledger=ledger)
            oi=evidence["original_identity"];ri=evidence["retained_identity"];ci=evidence["current_identity"]
            row.update(status="verified-historical-map" if special_dependency else "verified-historical-git",
                       bytes=ci[2],actual_sha256=ci[1],actual_git_blob_sha1=ci[0],
                       snapshot_commit=pinned,snapshot_path=target,snapshot_bytes=oi[2],
                       snapshot_sha256=oi[1],snapshot_git_blob_sha1=oi[0],
                       relocation_snapshot=retained,relocation_old_git_blob=ri[0],
                       relocation_old_sha256=ri[1],relocation_old_bytes=ri[2],
                       manifest_snapshot_commit=retained,manifest_snapshot_git_blob_sha1=mi[0],
                       manifest_snapshot_sha256=mi[1],
                       detail=("Exact original path-only W20 dependency mapped to actual current reviewed import-only source; no historical source hash or proof acceptance claimed."
                               if special_dependency else "Original manifest and historical source verified at exact Git snapshots. Current mapped source matches reviewed SHA and exact import-only transformation. Historical custody only; no current compilation or replay."))
        except (ValueError,TypeError,KeyError,OSError,UnicodeError) as error:
            row.update(status="missing",detail=str(error))
        return row
