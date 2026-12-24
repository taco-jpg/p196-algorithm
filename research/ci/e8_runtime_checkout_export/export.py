#!/usr/bin/env python3
"""Export official runtime bytes and public Git bundles; no P196 proof or query."""
import argparse, hashlib, json, os, re, resource, shutil, signal, stat, subprocess, sys, tarfile, time
from pathlib import Path, PurePosixPath

BRANCH = "research/e8-runtime-checkout-export"
REPOSITORY = "taco-jpg/p196-algorithm"
SOURCE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CHECKER_TREE = "2153faeae5e2e0fd2a8bc04bde47f0c81174dc20"
CHECKER_URL = "https://github.com/leanprover/lean4checker"
LEAN_URL = "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst"
AS_LIMIT = 8 * 1024**3

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1048576), b""): h.update(block)
    return h.hexdigest()

def save(path, obj):
    p = Path(path); p.parent.mkdir(parents=True, exist_ok=True)
    q = p.with_name(p.name+".tmp")
    q.write_text(json.dumps(obj, indent=2, sort_keys=True)+"\n"); q.replace(p)

def need(ok, text):
    if not ok: raise RuntimeError(text)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pins", required=True); ap.add_argument("--out", required=True)
    a = ap.parse_args()
    need(__debug__, "Python optimization is forbidden")
    repo, out = Path.cwd().resolve(), Path(a.out).resolve()
    need(not out.exists(), "Preserve prior exports")
    out.mkdir(parents=True); (out/"logs").mkdir(); (out/"runtime").mkdir(); (out/"source").mkdir()
    record = {"schema":1, "status":"started", "actions":[],
              "workflow_source":os.environ.get("GITHUB_SHA"), "run":os.environ.get("GITHUB_RUN_ID"),
              "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"), "official_checker_builds":0,
              "P196_proof_builds":0, "P196_replays":0, "data_queries":0,
              "environment_or_git_config_exported":False}
    receipt = out/"execution.json"; save(receipt, record)
    start = time.monotonic()
    cpu = min(os.sched_getaffinity(0))
    env = {k:v for k,v in os.environ.items()
           if not any(x in k.upper() for x in ("TOKEN","PASSWORD","SECRET","CREDENTIAL","AUTHORIZATION"))
           and not k.startswith(("GIT_CONFIG_", "GIT_TRACE"))}
    for key in ("PYTHONPATH","PYTHONHOME","LEAN_PATH","LEAN_SYSROOT","GIT_TRACE",
                "GIT_TRACE_CURL","GIT_CURL_VERBOSE","GIT_ASKPASS","SSH_ASKPASS"):
        env.pop(key, None)
    env.update(LEAN_NUM_THREADS="1", PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1",
               GIT_TERMINAL_PROMPT="0", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null")
    def limits():
        os.sched_setaffinity(0,{cpu})
        resource.setrlimit(resource.RLIMIT_AS,(AS_LIMIT,AS_LIMIT))
        resource.setrlimit(resource.RLIMIT_CPU,(1200,1205))
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    def stop(p):
        if p.poll() is None:
            os.killpg(p.pid, signal.SIGTERM)
            try: p.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL); p.wait(timeout=10)
    def run(label, argv, cwd=repo, wall=1210, capture=False):
        entry={"name":label,"argv":[str(x) for x in argv],"status":"started","cpu":cpu,
               "cpu_seconds":1200,"wall_limit":wall,"address_space_bytes":AS_LIMIT}
        record["actions"].append(entry); save(receipt,record)
        op, ep = out/"logs"/(label+".stdout.log"), out/"logs"/(label+".stderr.log")
        p=None; began=time.monotonic()
        try:
            with op.open("xb") as stdout, ep.open("xb") as stderr:
                p=subprocess.Popen([str(x) for x in argv],cwd=cwd,env=env,stdout=stdout,
                                   stderr=stderr,start_new_session=True,preexec_fn=limits)
                try: code=p.wait(timeout=wall)
                except subprocess.TimeoutExpired:
                    entry["wall_timeout"]=True; stop(p); raise RuntimeError("Command timeout: "+label)
            entry["exit_code"]=code; need(code==0,"Command failed: "+label)
            entry["status"]="passed"
            if capture:
                need(op.stat().st_size<=1048576,"Unexpected textual output size")
                return op.read_text().strip()
        except BaseException as error:
            if p is not None: stop(p)
            entry.update(status="failed",error_type=type(error).__name__); raise
        finally:
            entry["seconds"]=time.monotonic()-began
            for key,path in (("stdout",op),("stderr",ep)):
                if path.exists(): entry[key]={"path":path.relative_to(out).as_posix(),
                    "bytes":path.stat().st_size,"sha256":sha(path)}
            save(receipt,record)
    def bundle(label, directory, commit, tree):
        need(run(label+"-shallow",["git","rev-parse","--is-shallow-repository"],directory,capture=True)=="false",
             "Complete history is required for a standalone bundle")
        need(run(label+"-commit",["git","rev-parse",commit+"^{commit}"],directory,capture=True)==commit,
             "Wrong source commit")
        need(run(label+"-tree",["git","rev-parse",commit+"^{tree}"],directory,capture=True)==tree,
             "Wrong source tree")
        ref="refs/heads/e8-exported-"+label
        target=out/"source"/(label+".bundle")
        run(label+"-ref",["git","update-ref",ref,commit,""],directory)
        try:
            run(label+"-bundle",["git","-c","pack.threads=1","bundle","create","--version=2",target,ref],directory)
            need(target.stat().st_size<=2*1024**3,"Source bundle exceeds the export bound")
            with target.open("rb") as f:
                need(f.readline()==b"# v2 git bundle\n","Unexpected bundle format")
                header=[]
                while True:
                    line=f.readline(4096)
                    if line==b"\n":break
                    need(line and len(line)<4096 and not line.startswith(b"-"),"Bundle has prerequisites")
                    header.append(line.decode().strip())
                need(header==[commit+" "+ref],"Unexpected bundle refs")
            run(label+"-verify",["git","bundle","verify",target],directory)
            need(run(label+"-heads",["git","bundle","list-heads",target],directory,capture=True)==commit+" "+ref,
                 "Wrong exported bundle head")
        finally:run(label+"-remove-ref",["git","update-ref","-d",ref,commit],directory)
        return {"commit":commit,"tree":tree,"ref":ref,"path":target.relative_to(out).as_posix(),
                "bytes":target.stat().st_size,"sha256":sha(target),"prerequisites":[]}
    try:
        need(os.environ["GITHUB_REPOSITORY"]==REPOSITORY and os.environ["GITHUB_REF_NAME"]==BRANCH,
             "Wrong isolated repository branch")
        need(os.environ["GITHUB_RUN_ATTEMPT"]=="1","A fresh explicitly reviewed run is required")
        pins=Path(a.pins).resolve()
        need(sha(pins)==os.environ["PINS_SHA256"],"Plan hash mismatch")
        plan=json.loads(pins.read_text())
        need(sha(__file__)==plan["controller_sha256"] and plan["branch"]==BRANCH,"Controller binding mismatch")
        need(plan["source_commit"]==SOURCE and plan["source_tree"]==TREE,"Source commit pin mismatch")
        need(plan["release"]["url"]==LEAN_URL and plan["release"]["bytes"]==343842845,"Official release pin mismatch")
        need(plan["compiler_sha256"]==LEAN_SHA and plan["checker"]["binary_sha256"]==CHECKER_SHA,"Binary pins mismatch")
        need(plan["checker"]["commit"]==CHECKER_COMMIT and plan["checker"]["tree"]==CHECKER_TREE,"Checker pins mismatch")
        os.sched_setaffinity(0,{cpu})
        resource.setrlimit(resource.RLIMIT_AS,(AS_LIMIT,AS_LIMIT))
        resource.setrlimit(resource.RLIMIT_CPU,(2400,2405))
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        need(run("workflow-head",["git","rev-parse","HEAD"],capture=True)==os.environ["GITHUB_SHA"],
             "Checkout differs from workflow source")
        (out/"source-inputs").mkdir()
        for name,source in (("export.py",Path(__file__).resolve()),("source_pins.json",pins),
                            ("workflow.yml",repo/plan["workflow_path"])):
            shutil.copyfile(source,out/"source-inputs"/name)
        record.update(plan_sha256=sha(pins),release_identity=plan["release"])
        save(receipt,record)
        archive=out/"runtime/lean-4.19.0-linux.tar.zst"
        run("official-release",["curl","--fail","--location","--silent","--show-error","--proto","=https",
            "--connect-timeout","30","--max-time","600","--output",archive,LEAN_URL],wall=620)
        need(archive.stat().st_size==343842845,"Official release size mismatch")
        record.update(archive_sha256=sha(archive),archive_bytes=archive.stat().st_size)
        work=Path(os.environ["RUNNER_TEMP"])/"e8-runtime-export-working"
        need(not work.exists(),"Fresh working directory required"); work.mkdir()
        need(hasattr(tarfile,"data_filter"),"Python tarfile.data_filter is required")
        extract_entry={"name":"extract-official-release","status":"started","filter":"tarfile.data_filter"}
        record["actions"].append(extract_entry); save(receipt,record)
        proc=None
        try:
            with (out/"logs/zstd.stderr.log").open("xb") as log:
                proc=subprocess.Popen(["zstd","-dc",str(archive)],stdout=subprocess.PIPE,stderr=log,
                                      env=env,start_new_session=True,preexec_fn=limits)
                with tarfile.open(fileobj=proc.stdout,mode="r|") as tar:
                    count=0
                    for member in tar:
                        parts=PurePosixPath(member.name).parts
                        need(parts and parts[0]=="lean-4.19.0-linux" and ".." not in parts and ".git" not in parts,
                             "Unexpected official archive member")
                        tar.extract(member,path=work,filter="data");count+=1
                proc.stdout.close(); need(proc.wait(timeout=60)==0,"Decompression failed")
            extract_entry.update(status="passed",members=count)
        except BaseException as error:
            if proc is not None:stop(proc)
            extract_entry.update(status="failed",error_type=type(error).__name__);raise
        finally:save(receipt,record)
        prefix=(work/"lean-4.19.0-linux").resolve()
        compiler,lake=prefix/"bin/lean",prefix/"bin/lake"
        need(sha(compiler)==LEAN_SHA,"Compiler SHA256 mismatch")
        for name in ("Init.olean","Lean.olean","Std.olean","Lake.olean"):
            need((prefix/"lib/lean"/name).is_file(),"Incomplete standard library")
        env["PATH"]=str(prefix/"bin")+os.pathsep+env["PATH"]
        env["LEAN_SYSROOT"]=str(prefix)
        version=run("lean-version",[compiler,"--version"],capture=True)
        need("4.19.0" in version,"Unexpected compiler version")
        checker=(repo/"lean/.lake/lean4checker").resolve()
        record["checker_cache_present"]=checker.exists()
        if not checker.exists():
            checker.parent.mkdir(parents=True,exist_ok=True)
            run("checker-clone",["git","clone","--depth","1","--branch","v4.19.0",
                                CHECKER_URL,checker],wall=600)
        # A cached origin could contain credentials: compare privately, never log its value.
        origin=subprocess.run(["git","config","--get","remote.origin.url"],cwd=checker,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,timeout=30,preexec_fn=limits)
        need(origin.returncode==0 and origin.stdout.strip().removesuffix(b".git")==CHECKER_URL.encode(),
             "Checker origin differs from the official public repository")
        need(run("checker-commit",["git","rev-parse","HEAD"],checker,capture=True)==CHECKER_COMMIT,
             "Checker commit mismatch")
        run("checker-clean-before",["git","diff","--quiet","HEAD","--"],checker)
        binary=checker/".lake/build/bin/lean4checker"
        if not binary.is_file():
            record["official_checker_builds"]=1;save(receipt,record)
            run("checker-build",[lake,"build","lean4checker"],checker,wall=660)
        need(sha(binary)==CHECKER_SHA,"Checker SHA256 mismatch")
        run("checker-clean-after",["git","diff","--quiet","HEAD","--"],checker)
        copied=out/"runtime/lean4checker"
        shutil.copyfile(binary,copied);copied.chmod(0o755)
        need(sha(copied)==CHECKER_SHA,"Copied checker differs")
        if run("checker-shallow-before",["git","rev-parse","--is-shallow-repository"],checker,capture=True)=="true":
            run("checker-history",["git","fetch","--unshallow","--no-tags",CHECKER_URL,CHECKER_COMMIT],
                checker,wall=600)
        record["bundles"]={
            "p196":bundle("p196-source",repo,SOURCE,TREE),
            "checker":bundle("lean4checker-source",checker,CHECKER_COMMIT,CHECKER_TREE)}
        runtime_files={}
        for path in sorted(prefix.rglob("*")):
            rel=path.relative_to(prefix)
            need(".git" not in rel.parts,"Unexpected Git metadata in runtime")
            if path.is_symlink():
                need(path.resolve(strict=False).is_relative_to(prefix),"External runtime symlink")
                runtime_files[rel.as_posix()]={"kind":"symlink","target":os.readlink(path)}
            elif path.is_file():
                runtime_files[rel.as_posix()]={"kind":"file","bytes":path.stat().st_size,
                    "sha256":sha(path),"executable":bool(path.stat().st_mode&0o111)}
            else:need(path.is_dir(),"Unsupported runtime member")
        save(out/"runtime-files.json",{"prefix":"lean-4.19.0-linux","files":runtime_files,
                                       "compiler_sha256":LEAN_SHA})
        need(sha(pins)==record["plan_sha256"] and sha(__file__)==plan["controller_sha256"],"Control source changed")
        need(sha(archive)==record["archive_sha256"] and sha(compiler)==LEAN_SHA,"Runtime changed")
        need(sha(binary)==CHECKER_SHA and sha(copied)==CHECKER_SHA,"Checker changed")
        readme = (
            "# Official runtime and exact source checkout\n\n"
            "Status and hashes are in execution.json and MANIFEST.json. This export performs no P196 proof or query.\n\n"
            "The runtime archive is the complete official Linux Lean4.19.0 distribution. "
            "The compiler and checker are bound to the existing strict-gate hashes.\n\n"
            "Restore with tar --zstd -xf runtime/lean-4.19.0-linux.tar.zst in a fresh directory. "
            "The checker executable is runtime/lean4checker. Preserve executable mode. "
            "Use the extracted prefix/bin on PATH and set LEAN_SYSROOT to that prefix for a strict gate.\n\n"
            "For the repository: git init CHECKOUT; git -C CHECKOUT fetch /ABS/source/p196-source.bundle "
            "refs/heads/e8-exported-p196-source:refs/heads/restored; "
            "git -C CHECKOUT checkout --detach "+SOURCE+". "
            "No remote or authentication is required for this fetch. Verify HEAD and tree against execution.json.\n\n"
            "The checker-source bundle similarly retains the exact official commit "+CHECKER_COMMIT+". "
            "Bundles contain public Git objects and one explicit ref, without prerequisite objects. "
            "No .git/config, environment dump, authentication file, home directory or private cache is exported.\n\n"
            "Only the official checker tool may have been built when its cached executable was absent. "
            "This does not compile or recheck any P196 theorem. Actual build count is recorded separately.\n")
        (out/"README.md").write_text(readme)
        record.update(status="OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED",compiler_sha256=LEAN_SHA,
            compiler_version=version,checker_sha256=CHECKER_SHA,checker_commit=CHECKER_COMMIT,
            source_commit=SOURCE,source_tree=TREE,complete_official_distribution=True,
            mathematical_acceptance="UNCHANGED")
    except BaseException as error:
        record.update(status="failed",error_type=type(error).__name__,
                      error=str(error) if isinstance(error,RuntimeError) else "See bounded stage logs.")
        raise
    finally:
        record["seconds"]=time.monotonic()-start;save(receipt,record)
        files={}
        for path in sorted(out.rglob("*")):
            if path.is_file() and path.name!="MANIFEST.json":
                need(not path.is_symlink() and ".git" not in path.relative_to(out).parts,"Disallowed export member")
                files[path.relative_to(out).as_posix()]={"bytes":path.stat().st_size,"sha256":sha(path)}
        save(out/"MANIFEST.json",{"schema":1,"status":record["status"],"files":files,
             "manifest_excludes_itself":True,"P196_proof_or_query_execution":False})
        print(json.dumps({"status":record["status"],"manifest_sha256":sha(out/"MANIFEST.json"),
             "file_count":len(files),"bytes":sum(v["bytes"] for v in files.values())},sort_keys=True))

if __name__=="__main__":
    main()
