#!/usr/bin/env python3
"""Two new direct196 callers; never builds or replays accepted imports."""
import argparse,hashlib,importlib.util,io,json,os,re,resource,signal,stat,subprocess,sys,tarfile,time,zipfile
from pathlib import Path,PurePosixPath
SOURCE_COMMIT=os.environ["GITHUB_SHA"]
TOOLCHAIN="leanprover/lean4:v4.19.0"
LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
ARCHIVE_SHA="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
POLICY_SHA="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
AX=re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
ALLOWED={"propext","Classical.choice","Quot.sound"}
CANDIDATES=json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.OneNinePriorElevenThirdResidual","source":"research/checkpoints/serotine93-ten-eight-ten-ancestry/sources/OneNinePriorElevenThirdResidual.lean.txt","bytes":15725,"sha256":"c55e3af138bbc1318693d34de716fcf1ac5e101dd848568b43d6a2c350699c9c","audit":{"path":"audits/OneNinePriorElevenThirdResidual.lean","bytes":6647,"sha256":"88e04e8d5b6905f4a9510a50de4327e7e81b047ed9dd3fc3bc5b816c57367352"},"endpoints":["P196.Actual196NongrowthAdjacency.OneNinePriorElevenThirdResidual.first_hit_same_tuple_prior_eleven_third_residual"]},{"module":"P196.Actual196NongrowthAdjacency.OneNinePriorElevenEarlierClock","source":"research/checkpoints/serotine93-ten-eight-ten-ancestry/sources/OneNinePriorElevenEarlierClock.lean.txt","bytes":17544,"sha256":"49c81c506c12740085f60abf2ebe4ad9b68b4bad4e8a5c11c51f42ed37ed5525","audit":{"path":"audits/OneNinePriorElevenEarlierClock.lean","bytes":9854,"sha256":"3ad5c6f8b9b112575369e906377d7c08262d5787c48332c40df2f58f488308b5"},"endpoints":["P196.Actual196NongrowthAdjacency.OneNinePriorElevenEarlierClock.first_hit_same_tuple_prior_eleven_earlier_clock"]}]''')
def need(ok,message):
    if not ok: raise ValueError(message)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def unique(pairs):
    out={}
    for k,v in pairs:
        need(k not in out,"Repeated JSON key");out[k]=v
    return out
def js(raw): return json.loads(raw.decode("utf-8"),object_pairs_hook=unique)
def safe(name):
    need(isinstance(name,str) and bool(name) and "\x00" not in name,"Empty or NUL path")
    p=PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name and str(p)==name,"Unsafe path")
    return name
def read(path):
    path=Path(os.path.abspath(path))
    need(all(not p.is_symlink() for p in (path,*path.parents)),"Symlink input")
    st=path.stat();need(stat.S_ISREG(st.st_mode) and st.st_size<=256*1024**2,"Invalid input file")
    raw=path.read_bytes();need(len(raw)==st.st_size,"Input changed");return raw
def pin(raw,row):
    need(type(row["bytes"]) is int and len(raw)==row["bytes"],"Byte count mismatch")
    need(re.fullmatch(r"[0-9a-f]{64}",row["sha256"]) is not None and sha(raw)==row["sha256"],"SHA256 mismatch")
    return raw
def write(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:f.write(raw)
def save(path,value):
    tmp=path.with_name(path.name+".pending");tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n");os.replace(tmp,path)
def pointer(value,path):
    need(isinstance(path,str) and (path=="" or path.startswith("/")),"Invalid JSON pointer")
    for k in path[1:].split("/") if path else []:
        k=k.replace("~1","/").replace("~0","~")
        if isinstance(value,list):
            need(re.fullmatch(r"0|[1-9][0-9]*",k) is not None,"Invalid array index");value=value[int(k)]
        else:value=value[k]
    return value
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
def native(command,cwd,env,log):
    start=time.monotonic();timeout=False
    with log.open("xb") as f:
        p=subprocess.Popen(command,cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT,
                           start_new_session=True,preexec_fn=limits)
        try:p.wait(timeout=1200)
        except subprocess.TimeoutExpired:timeout=True
        finally:
            try:os.killpg(p.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:p.wait(timeout=5)
            except subprocess.TimeoutExpired:pass
            try:os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            p.wait()
    gone=False
    for _ in range(100):
        try:os.killpg(p.pid,0)
        except ProcessLookupError:gone=True;break
        time.sleep(.01)
    raw=read(log)
    return {"command":command,"cwd":str(cwd),"LEAN_PATH":env["LEAN_PATH"],"LEAN_NUM_THREADS":"1",
            "memory_bytes":8*1024**3,"cpu_seconds":1200,"wall_seconds":1200,"exit_code":p.returncode,
            "timed_out":timeout,"parent_reaped":True,"process_group_gone":gone,"seconds":time.monotonic()-start,
            "log":log.name,"log_sha256":sha(raw),"log_bytes":len(raw),
            "status":"PASS" if p.returncode==0 and not timeout and gone else "FAIL"}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("packet","source-root","carrier-root","output"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--expected-inputs",required=True)
    parser.add_argument("--prepare-only",action="store_true")
    for name in ("lean","checker","runtime-receipt"):parser.add_argument("--"+name,type=Path)
    parser.add_argument("--expected-runtime-receipt")
    a=parser.parse_args()
    for k,v in vars(a).items():
        if isinstance(v,Path):setattr(a,k,Path(os.path.abspath(v)))
    out=a.output
    need(not out.exists() and not out.is_symlink() and
         all(not out.is_relative_to(p) for p in (a.packet,a.source_root,a.carrier_root)),"Fresh external output required")
    out.mkdir(parents=True);frozen={};carriers={}
    result={"status":"INPUT_BINDING","source_commit":SOURCE_COMMIT,"expected_endpoint_count":2,
            "old_dependency_builds":0,"old_dependency_replays":0,"native_proof_invocations":0,
            "records":[],"axioms":{},"errors":[],
            "scope":"Two new direct196 residual/earlier-clock callers only: 243 authenticated original imports from accepted run59, two explicit endpoints, six new native stages; original contexts and keys retained; P196 unresolved."}
    try:
        def remember(path,raw):frozen[path]=sha(raw);return raw
        def snapshot():
            for path,digest in frozen.items():need(sha(read(path))==digest,"Bound file changed: "+str(path))
        raw=remember(a.packet/"inputs.json",read(a.packet/"inputs.json"))
        need(sha(raw)==a.expected_inputs,"Input manifest identity mismatch");control=js(raw)
        need(control["schema"]=="r93-archival-inputs-v1" and len(control["import_manifests"])==3,"Input scope mismatch")
        result["inputs_sha256"]=sha(raw);result["controller_sha256"]=sha(read(Path(__file__)))
        write(out/"controls/inputs.json",raw);write(out/"controls/strict_gate.py",read(Path(__file__)))
        selection_ref=control["selection_plan"]
        need(selection_ref["path"]=="direct196-selection.json","Unexpected selection-plan path")
        selected_raw=pin(remember(a.packet/selection_ref["path"],read(a.packet/selection_ref["path"])),selection_ref)
        selection=js(selected_raw)
        need(selection["schema"]=="r93-direct196-new-callers-original-selection-v1" and
             selection["status"]=="BOUND_ORIGINAL_ACCEPTED_IMPORTS" and
             selection["expected_accepted_import_count"]==243 and
             selection["old_dependency_builds"]==0 and selection["old_dependency_replays"]==0,
             "Original selected-import scope changed")
        write(out/"controls/direct196-selection.json",selected_raw)
        result["selection_plan_sha256"]=sha(selected_raw)

        policy_path=a.packet/"lean_source.py";policy_raw=remember(policy_path,read(policy_path))
        need(sha(policy_raw)==POLICY_SHA,"Unchanged shared source policy required")
        write(out/"controls/lean_source.py",policy_raw)
        spec=importlib.util.spec_from_file_location("r93_source_policy",policy_path)
        policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
        total=0
        for name,row in control["carriers"].items():
            safe(name);archive=pin(read(a.carrier_root/safe(row["path"])),row)
            fmt=row.get("format","tar.gz")
            need(fmt in {"tar.gz","zip"},"Unsupported carrier format")
            handle=(tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz") if fmt=="tar.gz" else
                    zipfile.ZipFile(io.BytesIO(archive),mode="r"))
            inventory={};carriers[name]=(handle,inventory,fmt)
            items=handle if fmt=="tar.gz" else handle.infolist()
            for item in items:
                if fmt=="tar.gz":
                    key=item.name;isdir=item.isdir();isfile=item.isfile();size=item.size
                    need(isdir or isfile,"Nonregular tar member")
                else:
                    key=item.filename;isdir=item.is_dir();size=item.file_size
                    mode=stat.S_IFMT(item.external_attr>>16)
                    need(item.orig_filename==key and not (item.flag_bits & 1),"NUL or encrypted ZIP member")
                    need(mode in ({0,stat.S_IFDIR} if isdir else {0,stat.S_IFREG}),"Nonregular ZIP member")
                    need(item.compress_type in {zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED},"Unsupported ZIP compression")
                while key.startswith("./"):key=key[2:]
                if isdir:key=key.rstrip("/")
                if not key and isdir:continue
                safe(key);need(key not in inventory,"Repeated carrier member")
                need(type(size) is int and 0<=size and (not isdir or size==0),"Invalid member size")
                total+=size;need(total<=512*1024**2 and len(inventory)<10000,"Carrier expansion limit")
                inventory[key]=item
        evidence_written={}
        def input_file(row):
            if "path" in row:
                need("carrier" not in row and "member" not in row,"Ambiguous file reference")
                path=a.packet/safe(row["path"]);return pin(remember(path,read(path)),row)
            handle,inventory,fmt=carriers[row["carrier"]];item=inventory[safe(row["member"])]
            if fmt=="tar.gz":
                need(item.isfile(),"Referenced member is not regular")
                size=item.size
            else:
                need(not item.is_dir(),"Referenced ZIP member is not regular")
                size=item.file_size
            need(size==row["bytes"] and size<=256*1024**2,"Referenced member size mismatch")
            stream=(handle.extractfile(item) if fmt=="tar.gz" else handle.open(item,"r"))
            with stream:
                return pin(stream.read(256*1024**2+1),row)
        imported={}
        for entry in control["import_manifests"]:
            path=a.packet/safe(entry["path"]);raw=pin(remember(path,read(path)),entry)
            write(out/"controls"/safe(entry["path"]),raw);manifest=js(raw)
            need(manifest["schema"]=="r93-accepted-imports-v1" and manifest["modules"],"Invalid import manifest")
            for row in manifest["modules"]:
                module=row["module"];need(re.fullmatch(r"(?:P196|P196Research13)(?:\.[A-Za-z0-9_]+)+",module) is not None,"Invalid module")
                stem=module.replace(".","/")
                source_name=row["source"].get("member",row["source"].get("path"))
                object_name=row["object"].get("member",row["object"].get("path"))
                need(isinstance(source_name,str) and isinstance(object_name,str) and
                     source_name.endswith(stem+".lean") and object_name.endswith(stem+".olean"),
                     "Module filename mismatch")
                source,obj=input_file(row["source"]),input_file(row["object"])
                trace=input_file(row["trace"]) if "trace" in row else None
                if trace is not None:
                    need(sha(TOOLCHAIN.encode()+obj+trace)==row["accepted_key"],"Original accepted key mismatch")
                need(row.get("evidence"),"Original acceptance evidence required");assertion_values=[]
                for evidence in row["evidence"]:
                    eraw=input_file(evidence["file"]);document=js(eraw)
                    need(evidence["assertions"],"Empty evidence assertions")
                    for check in evidence["assertions"]:
                        value=pointer(document,check["pointer"])
                        need(type(value) is type(check["equals"]) and value==check["equals"],"Acceptance assertion mismatch")
                        assertion_values.append(value)
                    ep=out/"evidence"/(sha(eraw)+".json")
                    if ep not in evidence_written:write(ep,eraw);evidence_written[ep]=True
                identity=(sha(source),sha(obj),sha(trace) if trace is not None else None)
                if module in imported:need(imported[module]["identity"]==identity,"Conflicting accepted import")
                else:imported[module]={"source":source,"object":obj,"trace":trace,
                                      "identity":identity,"accepted_key":row.get("accepted_key")}
        expected_imports={"P196.Actual196NongrowthAdjacency.Basic","P196.Actual196NongrowthAdjacency.FullWordPath","P196.Actual196NongrowthAdjacency.GrowingThirteenClockZeroOneProfile","P196.Actual196NongrowthAdjacency.GrowingThirteenEarlierHistory","P196.Actual196NongrowthAdjacency.GrowingThirteenFourCases","P196.Actual196NongrowthAdjacency.GrowingThirteenLateWidthEleven","P196.Actual196NongrowthAdjacency.GrowingThirteenNongrowingEarlierProfile","P196.Actual196NongrowthAdjacency.GrowingThirteenPredecessor","P196.Actual196NongrowthAdjacency.GrowingThirteenSecondHighWidthTwelve","P196.Actual196NongrowthAdjacency.GrowingThirteenWidthTen","P196.Actual196NongrowthAdjacency.Incoming1000MaximalNine","P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary","P196.Actual196NongrowthAdjacency.Incoming1000Prefix","P196.Actual196NongrowthAdjacency.IncomingFifteenSixFifteenNine","P196.Actual196NongrowthAdjacency.IncomingFourNineTenEight","P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeen","P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenReachable","P196.Actual196NongrowthAdjacency.IncomingNineParity","P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix","P196.Actual196NongrowthAdjacency.IncomingResidualFourth","P196.Actual196NongrowthAdjacency.IncomingSixTwelveProfileGrowth","P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenRefinedAncestry","P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenThreeStepAncestry","P196.Actual196NongrowthAdjacency.NineRuns","P196.Actual196NongrowthAdjacency.NongrowthPrefix","P196.Actual196NongrowthAdjacency.OneNineGrowthHead","P196.Actual196NongrowthAdjacency.OneNineNextColumn","P196.Actual196NongrowthAdjacency.OneNinePriorElevenLateWidth","P196.Actual196NongrowthAdjacency.OneNinePriorElevenRefinement","P196.Actual196NongrowthAdjacency.OneNineResidual","P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth","P196.Actual196NongrowthAdjacency.PriorClockTen","P196.Actual196NongrowthAdjacency.PriorClockTenNoEight","P196.Actual196NongrowthAdjacency.Profiles","P196.Actual196NongrowthAdjacency.SixTwelveSeventeenAncestryClock","P196.Actual196NongrowthAdjacency.SuccessorPrefix16410","P196.Actual196NongrowthAdjacency.TenEightTenAncestry","P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry","P196.Actual196NongrowthAdjacency.TenEightTenFourthBound","P196.Actual196NongrowthAdjacency.TenEightTenFutureFourth","P196.Actual196NongrowthAdjacency.TenEightTenGrowth","P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry","P196.Actual196NongrowthAdjacency.TwoNongrowthHead","P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.Agent124PrefixK","P196.Agent104P620Witness.FastInverse","P196.Agent104P620Witness.FastRowsBase","P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ShortBoundary","P196.Agent105NumericDecoder.Agent105DecoderLocal9df76b","P196.Agent107FoldedTransducer.Agent107TransducerDefs","P196.Agent107FoldedTransducer.Agent107TransducerOutput","P196.Agent107FoldedTransducer.Agent107TransducerPath","P196.Agent117P2641.Agent124CodeCert","P196.Agent117P2641.Agent124FastPred","P196.Agent117P2641.Agent124LeadOne","P196.Agent117P2641.Agent124PrefixL","P196.Agent117P2641.Agent124PrefixR","P196.Agent124ForwardInvariant.A124W3Branch","P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001","P196.Agent124ForwardInvariant.A124W3Final","P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Agent1PeriodicEighteenReturn.RunAncestry","P196.Agent2OverflowFibers.Agent2OverflowActual","P196.Agent2SaturatedProfile.TemplateStep","P196.Direct196History100.Actual","P196.Direct196History100.Criterion","P196.Direct196History100.Physical","P196.Direct196History100.Scalar","P196.Direct196Nongrowth.Actual","P196.Direct196Nongrowth.ActualFour","P196.Direct196Nongrowth.ActualTwo","P196.Direct196Nongrowth.Double","P196.Direct196Nongrowth.DoubleProfiles","P196.Direct196Nongrowth.EntryFrontier","P196.Direct196Nongrowth.FirstHitReduction","P196.Direct196Nongrowth.FourEntry","P196.Direct196Nongrowth.FourEntryPrefix","P196.Direct196Nongrowth.FourEntryPrevious","P196.Direct196Nongrowth.FourEntrySecond","P196.Direct196Nongrowth.FourEntryStrong","P196.Direct196Nongrowth.FullProfiledFrontier","P196.Direct196Nongrowth.GlobalFrontier","P196.Direct196Nongrowth.IncomingEighteenPair","P196.Direct196Nongrowth.IncomingNineEighteen","P196.Direct196Nongrowth.IncomingNineNine","P196.Direct196Nongrowth.LastGrowthWindow","P196.Direct196Nongrowth.OneNineClockFrontier","P196.Direct196Nongrowth.OneNineEntryFrontier","P196.Direct196Nongrowth.OuterOneSupport","P196.Direct196Nongrowth.OuterOneSupportScalar","P196.Direct196Nongrowth.OuterOneSupportWitness","P196.Direct196Nongrowth.OverflowEntryPrefix","P196.Direct196Nongrowth.ProfiledFrontier","P196.Direct196Nongrowth.Profiles","P196.Direct196Nongrowth.Scalar","P196.Direct196Nongrowth.StrongEntryFrontier","P196.Direct196Nongrowth.ThreeEntryEarlierGrowth","P196.Direct196Nongrowth.Triple","P196.Direct196Nongrowth.TripleProduct","P196.Direct196Nongrowth.TripleProductConstraints","P196.Direct196Nongrowth.TripleProductProfiles","P196.Direct196Nongrowth.TripleProfiles","P196.Direct196Overflow.AFirstHitReducedCoverage","P196.Direct196Overflow.AFourthColumnObstruction","P196.Direct196Overflow.ANongrowthEntry","P196.Direct196Overflow.AOddSourceExclusion","P196.Direct196Overflow.AOddSourceHistory","P196.Direct196Overflow.AOddSourcePrefix","P196.Direct196Overflow.BFifthActual","P196.Direct196Overflow.BFourthActual","P196.Direct196Overflow.BFullExclusion","P196.Direct196Overflow.BTwoOverflowActual","P196.Direct196Overflow.BTwoOverflowObstruction","P196.Direct196Overflow.Boundary","P196.Direct196Overflow.DigitBoundary","P196.Direct196Overflow.Finite110","P196.Direct196Overflow.FirstHitNonfullCoverage","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.Prefix101001Seventh","P196.Direct196Overflow.Prefix101001SeventhData","P196.Direct196Overflow.Prefix101001SeventhRows0","P196.Direct196Overflow.Prefix101001SeventhRows1","P196.Direct196Overflow.Prefix101001SeventhRows10","P196.Direct196Overflow.Prefix101001SeventhRows11","P196.Direct196Overflow.Prefix101001SeventhRows12","P196.Direct196Overflow.Prefix101001SeventhRows13","P196.Direct196Overflow.Prefix101001SeventhRows14","P196.Direct196Overflow.Prefix101001SeventhRows15","P196.Direct196Overflow.Prefix101001SeventhRows2","P196.Direct196Overflow.Prefix101001SeventhRows3","P196.Direct196Overflow.Prefix101001SeventhRows4","P196.Direct196Overflow.Prefix101001SeventhRows5","P196.Direct196Overflow.Prefix101001SeventhRows6","P196.Direct196Overflow.Prefix101001SeventhRows7","P196.Direct196Overflow.Prefix101001SeventhRows8","P196.Direct196Overflow.Prefix101001SeventhRows9","P196.Direct196Overflow.Prefix101001SeventhShort","P196.Direct196Overflow.Prefix101001SeventhShortBase","P196.Direct196Overflow.Prefix101001SeventhShortSlices0","P196.Direct196Overflow.Prefix101001SeventhShortSlices1","P196.Direct196Overflow.Prefix101001SeventhShortSlices2","P196.Direct196Overflow.Prefix101001SeventhShortSlices3","P196.Direct196Overflow.Prefix101001SeventhShortSlices4","P196.Direct196Overflow.Prefix101001SeventhShortSlices5","P196.Direct196Overflow.Prefix101001SeventhShortSlices6","P196.Direct196Overflow.Prefix101001SeventhShortSlices7","P196.Direct196Overflow.Prefix101001SeventhShortSlices8","P196.Direct196Overflow.Prefix101001SeventhShortSlices9","P196.Direct196Overflow.Prefix10101Sixth","P196.Direct196Overflow.Prefix10101SixthData","P196.Direct196Overflow.Prefix10101SixthRows0","P196.Direct196Overflow.Prefix10101SixthRows1","P196.Direct196Overflow.Prefix10101SixthRows2","P196.Direct196Overflow.Prefix10101SixthRows3","P196.Direct196Overflow.Prefix10101SixthShort","P196.Direct196Overflow.Prefix1011Fifth","P196.Direct196Overflow.Prefix1100Sixth","P196.Direct196Overflow.Prefix11011","P196.Direct196Overflow.ReflectedANine","P196.Direct196Overflow.ReflectedANineActual","P196.Direct196Overflow.ReflectedANineEntrance","P196.Direct196Overflow.ReflectedANineGuarded","P196.Direct196Overflow.ReflectedRun","P196.Direct196Overflow.RegularFullOddOverflow","P196.Direct196Overflow.RegularInverse","P196.Direct196Overflow.RegularPrefixGuard","P196.Direct196Overflow.RegularQuotient","P196.Direct196Overflow.SeventhBoundary","P196.Direct196Overflow.SixthBoundary","P196.Direct196Overflow.ZeroGap196","P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapAActual","P196.Direct196Overflow.ZeroGapAFirstHit","P196.Direct196Overflow.ZeroGapAFull","P196.Direct196Overflow.ZeroGapAImageWidth","P196.Direct196Overflow.ZeroGapANine","P196.Direct196Overflow.ZeroGapASecond","P196.Direct196Overflow.ZeroGapASecondActual","P196.Direct196Overflow.ZeroGapAValue","P196.Direct196Overflow.ZeroGapAWhole","P196.Direct196Overflow.ZeroGapB","P196.Direct196Overflow.ZeroGapBActual","P196.Direct196Overflow.ZeroGapBFull","P196.Direct196Overflow.ZeroGapBImageWidth","P196.Direct196Overflow.ZeroGapBSecond","P196.Direct196Overflow.ZeroGapBSecondActual","P196.Direct196Overflow.ZeroGapBThirdActual","P196.Direct196Overflow.ZeroGapBValue","P196.Direct196Overflow.ZeroGapBWhole","P196.Direct196Overflow.ZeroGapCoverage","P196.Drafts.Agent106RunBirths.ModuleAttempt01","P196.Drafts.Agent106RunBirths.OverflowBirths","P196.Drafts.Agent19Session8ff2acAgent19Session8ff2ac.ResidualFivePredecessorFilter","P196.Drafts.Agent3PrefixContraction.PathCounts","P196.Drafts.Agent3TwoHistory.ActualWords","P196.Drafts.Agent3TwoHistory.InverseFibers","P196.Drafts.Agent3TwoHistory.WordBridge","P196.Drafts.Agent7OddNooverflowFibers.SharpMaximum","P196.Drafts.Agent7RunPopulationRenewal.AncestryExtinction","P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonCounts","P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonDefinitions","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Foundations.ActualWordBridge","P196.Foundations.Agent1PeriodicCenterStrip","P196.Foundations.Agent1PeriodicDigits","P196.Foundations.Agent1PeriodicGuard","P196.Foundations.Agent1PeriodicGuardFacts","P196.Foundations.Agent1PeriodicOuterStrip","P196.Foundations.Agent1PeriodicParity","P196.Foundations.Agent1PeriodicPositivity","P196.Foundations.Agent1PeriodicQuotient","P196.Foundations.Agent1PeriodicSlices","P196.Foundations.Agent1PeriodicValidity","P196.Foundations.Agent1PeriodicZeroNumeric","P196.Foundations.Agent1PeriodicZeroPeriod","P196.Foundations.Agent1RepeatedBlock","P196.Foundations.Agent1RepeatedBlockContext","P196.Foundations.IncomingCarry","P196.Foundations.LychrelDigitSums","P196.Foundations.PeriodObstructions","P196.Foundations.PrefixSemantics","P196.N152CarrySeparation.CarrySeparation","P196.N152CarrySeparation.NeutralRunInverse","P196.N152CarrySeparation.TraceExit","P196.PaperEvenProfiles.Main","P196.PaperLowCenters.CentralAncestry","P196.PaperLowCenters.Quantitative","P196.PaperLowCenters.Recurrence","P196.PaperLowCenters.Step","P196Research13.BNonfullMinimumWidth","P196Research13.BNonfullSuffix","P196Research13.BNonfullSuffixNumeric"}
        need(set(imported)==expected_imports,"Exactly 243 accepted caller imports required")
        expected=dict(selection["selected_export_modules"])
        need(len(expected)==238 and len(selection["late_width"]["module_rows"])==3 and
             len(selection["accepted_callers"])==2,
             "Original context selection count changed")
        for row in selection["late_width"]["module_rows"]+selection["accepted_callers"]:
            module=row["module"];need(module not in expected,"Repeated selected original module")
            expected[module]=row
        need(set(expected)==expected_imports,"Selection plan differs from fixed caller closure")
        for module,row in expected.items():
            trace=row.get("trace")
            identity=(row["source"]["sha256"],row["object"]["sha256"],trace["sha256"] if trace else None)
            need(imported[module]["identity"]==identity and
                 imported[module]["accepted_key"]==row.get("accepted_key"),
                 "Original selected source/object/trace/key identity changed")
        research13={"P196Research13.BNonfullMinimumWidth","P196Research13.BNonfullSuffix",
                    "P196Research13.BNonfullSuffixNumeric"}
        need({n for n in imported if n.startswith("P196Research13.")}==research13,
             "Unexpected original P196Research13 module")
        for module,source_sha,object_sha in (
            ("P196.Agent1PeriodicEighteenReturn.RunAncestry","d3728fa7a54007de9d698a5810fb4e5275215f438595c6510e2bbaab50eb7781","172e717a0ebb6af04ff14634b727a95867a9973236606f6b6bdc4ea2ff291cf2"),
            ("P196.Drafts.Agent106RunBirths.OverflowBirths","3b58692a71b0ab3e7ae32dac6cb255f994c5fd2a70435a38a876007f0c4f4709","af4493ef576ed0a40ab7bad99da4bb8a0353cf2009cc2d873252512c5a05007a")):
            need(imported[module]["identity"]==(source_sha,object_sha,None) and
                 imported[module]["accepted_key"] is None,
                 "Selected original Global207 variant acquired another context identity")
        new={}
        for row in CANDIDATES:
            need(row["module"] not in imported,"Candidate cannot be reused as an accepted import")
            path=a.source_root/safe(row["source"]);src=pin(remember(path,read(path)),row)
            path=a.packet/safe(row["audit"]["path"]);audit=pin(remember(path,read(path)),row["audit"])
            for text in (src.decode("utf-8"),audit.decode("utf-8")):
                clean=policy.strip(text)
                need(not list(policy.banned_matches(clean)) and not list(policy.meta_matches(clean)),"Source-policy violation")
            need(re.findall(r"(?m)^#print axioms (\S+)\s*$",audit.decode())==row["endpoints"],"Audit endpoint mismatch")
            need(audit.decode().count("#check (")==len(row["endpoints"]),"Expected type count mismatch")
            new[row["module"]]={"source":src,"audit":audit}
        sources={n:r["source"] for n,r in imported.items()};sources.update({n:r["source"] for n,r in new.items()})
        work=out/"work";work.mkdir();external=set()
        for module,src in sources.items():
            for dep in policy.imports(src.decode("utf-8")):
                if dep.startswith(("P196.","P196Research13.")):need(dep in sources,"Unbound project import: "+dep)
                else:
                    need(dep.split(".")[0] in {"Init","Std","Lean","Lake"},"Unexpected external import");external.add(dep)
            dest=work/(module.replace(".","/")+".lean");write(dest,src);remember(dest,src)
            if module in imported:
                for suffix,raw in ((".olean",imported[module]["object"]),(".trace",imported[module]["trace"])):
                    if raw is not None:
                        path=work/(module.replace(".","/")+suffix);write(path,raw);remember(path,raw)
        for row in CANDIDATES:
            path=out/safe(row["audit"]["path"]);write(path,new[row["module"]]["audit"]);remember(path,new[row["module"]]["audit"])
        result["imports"]={n:{"source_sha256":r["identity"][0],"object_sha256":r["identity"][1],
                              "trace_sha256":r["identity"][2],"accepted_key":r["accepted_key"]} for n,r in sorted(imported.items())}
        result["status"]="PREFLIGHT_INPUTS_BOUND";save(out/"result.json",result)
        if a.prepare_only:snapshot();return 0

        need(all((a.lean,a.checker,a.runtime_receipt,a.expected_runtime_receipt)),"Pinned runtime required")
        rr=remember(a.runtime_receipt,read(a.runtime_receipt))
        need(sha(rr)==a.expected_runtime_receipt,"Runtime receipt identity mismatch");rt=js(rr)
        lean_raw,checker_raw=read(a.lean),read(a.checker)
        need(sha(lean_raw)==LEAN_SHA==rt["lean_binary"]["sha256"],"Compiler identity mismatch")
        need(sha(checker_raw)==rt["checker_binary"]["sha256"] and rt["checker_source_commit"]==CHECKER_COMMIT and
             rt["install_provenance"]["archive_sha256"]==ARCHIVE_SHA,"Official runtime provenance mismatch")
        need(Path(rt["lean_binary"]["path"])==a.lean and Path(rt["checker_binary"]["path"])==a.checker,"Runtime path mismatch")
        remember(a.lean,lean_raw);remember(a.checker,checker_raw);toolchain=a.lean.parent.parent
        need(all(not (toolchain/"lib/lean"/root).exists() for root in ("P196","P196Research13")),"Runtime project shadowing")
        for dep in external:
            need((toolchain/"lib/lean"/(dep.replace(".","/")+".olean")).is_file(),"Missing external runtime import: "+dep)
        write(out/"controls/runtime-receipt.json",rr);result["runtime_receipt_sha256"]=sha(rr)
        env={k:os.environ[k] for k in ("HOME","USER","LANG","TMPDIR") if k in os.environ}
        env.update(PATH=str(toolchain/"bin")+os.pathsep+os.defpath,LEAN_PATH=str(work),LEAN_SYSROOT=str(toolchain),LEAN_NUM_THREADS="1")
        for row in CANDIDATES:
            module=row["module"];src=work/(module.replace(".","/")+".lean");obj=src.with_suffix(".olean")
            audit=out/safe(row["audit"]["path"])
            for stage in ("compile","replay","audit"):
                snapshot();need(stage!="compile" or not obj.exists(),"Candidate object must be fresh")
                command=([str(a.lean),"-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false","-j1","-o",str(obj),str(src)] if stage=="compile" else
                         [str(a.checker),"-v",module] if stage=="replay" else
                         [str(a.lean),"-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false","-j1",str(audit)])
                before=sha(read(obj)) if obj.exists() else None
                log=out/(module.rsplit(".",1)[1]+"-"+stage+".log")
                result["status"]="RUNNING_"+stage.upper();result["pending"]={"module":module,"command":command,"log":log.name}
                save(out/"result.json",result)
                rec=native(command,work,env,log)
                rec.update(module=module,stage=stage,source_sha256=row["sha256"],
                           audit_source_sha256=row["audit"]["sha256"],input_object_sha256=before)
                result["native_proof_invocations"]+=1
                if obj.exists():rec.update(object_sha256=sha(read(obj)),object_bytes=obj.stat().st_size)
                result["records"].append(rec);save(out/"result.json",result);snapshot()
                need(rec["status"]=="PASS","Native stage failed: "+module+":"+stage)
                need(obj.is_file(),"Missing candidate object")
                if stage=="compile":remember(obj,read(obj))
                else:need(rec["object_sha256"]==before,"Candidate object changed")
                text=read(log).decode("utf-8")
                if stage=="replay":
                    need(re.findall(r"(?m)^replaying\s+(\S+)\s*$",text)==[module],"Official replay marker mismatch")
                if stage=="audit":
                    found={}
                    for ep,axioms in AX.findall(text.replace("\n "," ")):
                        need(ep not in found,"Repeated axiom result")
                        found[ep]=[x.strip() for x in axioms.split(",") if x.strip()]
                    need(set(found)==set(row["endpoints"]),"Missing or extra imported axiom result")
                    need(all(set(v)<=ALLOWED for v in found.values()),"Unapproved axiom")
                    result["axioms"].update(found)
                save(out/"result.json",result)
        snapshot();need(result["native_proof_invocations"]==6 and len(result["axioms"])==2,"Incomplete gate scope")
        result.pop("pending",None);result["status"]="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
        save(out/"result.json",result);return 0
    except BaseException as error:
        result["status"]="FAILED";result["errors"].append({"type":type(error).__name__,"message":str(error)})
        save(out/"result.json",result);print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True);return 1
    finally:
        for handle,_,_ in carriers.values():handle.close()
if __name__=="__main__":raise SystemExit(main())
