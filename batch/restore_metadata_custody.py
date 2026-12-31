#!/usr/bin/env python3
"""Restore exact current95 metadata from already hydrated ordinary Git custody.
No network, artifact acquisition, Git writes, ref mutation, Lean, or candidate installation.
The complete source selection, genuine Root DATA and whole selected gzip inverses are mandatory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import stat
import subprocess
import sys
import types
import zlib

def need(value,label):
    if not value:
        raise ValueError(label)

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def read_regular(path,cap):
    path=Path(path)
    need(not path.is_symlink(),"READER_SYMLINK_INPUT")
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    try:
        before=os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and 0<=before.st_size<=cap,
             "READER_REGULAR_BOUNDED_FILE")
        chunks=[];count=0
        while True:
            block=os.read(fd,min(65536,cap+1-count))
            if not block:break
            count+=len(block);need(count<=cap,"READER_INPUT_CAP");chunks.append(block)
        after=os.fstat(fd)
        need(count==before.st_size and
             (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==
             (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns),
             "READER_INPUT_CHANGED")
        return b"".join(chunks)
    finally:
        os.close(fd)

def load_adapter(root,sha256):
    path=root/"append_metadata_input.py"
    raw=read_regular(path,262144)
    need(isinstance(sha256,str) and len(sha256)==64 and hashlib.sha256(raw).hexdigest()==sha256,
         "EXACT_SELECTED_METADATA_ADAPTER")
    module=types.ModuleType("_p196_current95_metadata_adapter")
    module.__file__=str(path);sys.modules[module.__name__]=module
    exec(compile(raw,str(path),"exec"),module.__dict__)
    return module

def git_read(repo,args,cap):
    digest=lambda value:isinstance(value,str) and len(value)==40 and all(c in "0123456789abcdef" for c in value)
    allowed=((len(args)==3 and args[:2] in (["cat-file","commit"],["cat-file","blob"]) and digest(args[2]))
             or (len(args)==6 and args[:5]==["ls-tree","-r","-l","-z","--full-tree"] and digest(args[5])))
    need(allowed,"READER_READ_ONLY_GIT_COMMAND")
    env={k:v for k,v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_TERMINAL_PROMPT="0",GIT_NO_LAZY_FETCH="1",GIT_NO_REPLACE_OBJECTS="1",
               GIT_OPTIONAL_LOCKS="0",GIT_PAGER="cat",GIT_CONFIG_NOSYSTEM="1",GIT_CONFIG_GLOBAL="/dev/null")
    program=str(Path(shutil.which("git") or "").resolve(strict=True))
    need(Path(program).is_file(),"READER_GIT_EXECUTABLE")
    command=[program,"--no-optional-locks","--literal-pathspecs","-c","protocol.allow=never",
             "-c","core.hooksPath=/dev/null","-c","core.fsmonitor=false","-c","core.untrackedCache=false",
             "-C",str(repo)]+args
    result=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                          env=env,timeout=45,check=False)
    need(len(result.stdout)<=cap and len(result.stderr)<=65536,"READER_GIT_OUTPUT_BOUND")
    need(result.returncode==0,"READER_MISSING_OR_FAILED_GIT_OBJECT:"+result.stderr[:1024].decode("utf-8",errors="replace"))
    return result.stdout

def typed_tree(A,I,raw,expected):
    need(isinstance(raw,bytes) and len(raw)<=A.METADATA_TRANSPORT_LIMITS["tree_bytes"]
         and raw.endswith(b"\0"),"COMPLETE_TYPED_CUSTODY_TREE")
    rows={}
    for record in raw[:-1].split(b"\0"):
        header,path=record.split(b"\t",1)
        mode,kind,blob,size=header.decode("ascii").split()
        path=A.safe_path(path.decode("utf-8",errors="strict"))
        need(path not in rows and mode=="100644" and kind=="blob"
             and A.digest(blob,40) and size.isdecimal(),"TYPED_CUSTODY_LEAF")
        count=int(size)
        need(0<=count<=A.METADATA_TRANSPORT_LIMITS["catalog_bytes"],"TYPED_CUSTODY_LEAF_SIZE")
        rows[path]={"mode":mode,"git_blob":blob,"bytes":count}
        need(len(rows)<=4096,"TYPED_CUSTODY_LEAF_COUNT")
    need(I.hierarchy_hash(rows)==expected,"ACTUAL_WHOLE_CUSTODY_TREE_HASH")
    return rows

def write_new(path,raw,cap):
    need(len(raw)<=cap and not path.exists() and not path.is_symlink(),"READER_NEW_FILE_BOUND")
    path.parent.mkdir(parents=True,exist_ok=True,mode=0o700)
    with path.open("xb") as stream:
        stream.write(raw);stream.flush();os.fsync(stream.fileno())
    path.chmod(0o600)

def inflate_member(A,repo,row,destination,read_git=git_read):
    """Single gzip member, checked CRC, no trailing member, bounded streaming output."""
    expected=row["identity"];compressed=row["compressed_identity"]
    need(not destination.exists() and not destination.is_symlink(),"GZIP_FRESH_DESTINATION")
    destination.parent.mkdir(parents=True,exist_ok=True,mode=0o700)
    inflater=zlib.decompressobj(16+zlib.MAX_WBITS)
    raw_sha=hashlib.sha256();raw_git=hashlib.sha1(b"blob "+str(expected["bytes"]).encode("ascii")+b"\0")
    wire_sha=hashlib.sha256();wire_git=hashlib.sha1(b"blob "+str(compressed["bytes"]).encode("ascii")+b"\0")
    raw_count=wire_count=0
    with destination.open("xb") as output:
        def emit(block):
            nonlocal raw_count
            raw_count+=len(block)
            need(raw_count<=expected["bytes"]<=A.FILE_CAP,"GZIP_INFLATED_BOUND")
            output.write(block);raw_sha.update(block);raw_git.update(block)
        for part in row["parts"]:
            need(part["offset"]==wire_count,"GZIP_EXACT_PART_OFFSET")
            wire=read_git(repo,["cat-file","blob",part["identity"]["git_blob"]],part["identity"]["bytes"])
            A.authenticate(wire,part["identity"],"whole gzip part")
            wire_count+=len(wire)
            need(wire_count<=compressed["bytes"]<=A.TOTAL_CAP,"GZIP_COMPRESSED_BOUND")
            wire_sha.update(wire);wire_git.update(wire)
            pending=wire
            while pending:
                need(not inflater.eof,"GZIP_TRAILING_OR_SECOND_MEMBER")
                before=len(pending)
                block=inflater.decompress(pending,65536)
                pending=inflater.unconsumed_tail
                need(not inflater.unused_data,"GZIP_TRAILING_OR_SECOND_MEMBER")
                emit(block)
                need(block or len(pending)<before,"GZIP_INFLATER_STALLED")
        while not inflater.eof:
            block=inflater.decompress(b"",65536)
            if not block:break
            emit(block)
        need(inflater.eof and not inflater.unused_data and not inflater.unconsumed_tail,
             "GZIP_COMPLETE_SINGLE_MEMBER_AND_CRC")
        output.flush();os.fsync(output.fileno())
    destination.chmod(0o600)
    need({"bytes":wire_count,"sha256":wire_sha.hexdigest(),"git_blob":wire_git.hexdigest()}==compressed,
         "WHOLE_COMPRESSED_GZIP_IDENTITY")
    need({"bytes":raw_count,"sha256":raw_sha.hexdigest(),"git_blob":raw_git.hexdigest()}==expected,
         "WHOLE_UNCOMPRESSED_ORIGINAL_IDENTITY")
    return {"catalog_path":row["path"],"identity":expected,"compressed_identity":compressed,
            "parts":row["parts"],"whole_gzip_inverse":True,"gzip_CRC_verified":True}

def restore(A,I,repo,out,profile,profile_pin,binding_raw,adoption_raw,source,files,receipts,bridge,
            read_git=git_read,self_pin=None):
    custody,expected=A.metadata_transport_selection(profile,profile_pin,binding_raw,adoption_raw,
                                                     files,receipts,bridge)
    need(self_pin==profile["metadata_transport"]["reader"],"EXACT_SELECTED_CUSTODY_READER")
    repo=Path(repo).resolve(strict=True);out=Path(out).absolute()
    parent=out.parent.resolve(strict=True)
    need(repo.is_dir() and parent.is_dir() and not out.exists() and not out.is_symlink()
         and not parent.is_relative_to(repo) and not repo.is_relative_to(parent/out.name),
         "FRESH_EXTERNAL_CUSTODY_RESTORATION")
    out=parent/out.name;out.mkdir(mode=0o700)
    evidence=out/"evidence";evidence.mkdir(mode=0o700)
    export=out/"export";export.mkdir(mode=0o700)
    commit_raw=read_git(repo,["cat-file","commit",custody["custody"]["commit"]],1048576)
    A.metadata_commit_record(commit_raw,custody["custody"],custody["candidate"]["commit"])
    write_new(evidence/"custody-commit.raw",commit_raw,1048576)
    tree_raw=read_git(repo,["ls-tree","-r","-l","-z","--full-tree",custody["custody"]["tree"]],
                      A.METADATA_TRANSPORT_LIMITS["tree_bytes"])
    actual=typed_tree(A,I,tree_raw,custody["custody"]["tree"])
    write_new(evidence/"custody-typed-tree.raw",tree_raw,A.METADATA_TRANSPORT_LIMITS["tree_bytes"])
    need(actual.get("catalog.json")=={"mode":"100644","git_blob":custody["catalog"]["git_blob"],
                                     "bytes":custody["catalog"]["bytes"]},"ACTUAL_TYPED_CATALOG")
    catalog_raw=read_git(repo,["cat-file","blob",custody["catalog"]["git_blob"]],custody["catalog"]["bytes"])
    catalog,declared,selected=A.metadata_catalog(I,catalog_raw,custody,bridge)
    need(actual==declared,"COMPLETE_CATALOG_ACTUAL_TYPED_LEAF_DOMAIN")
    write_new(export/"transport-catalog.json",catalog_raw,A.METADATA_TRANSPORT_LIMITS["catalog_bytes"])
    proofs={};observations={};total=compressed_total=0
    for name,row in sorted(selected.items()):
        A.safe_path(name)
        total+=row["identity"]["bytes"];compressed_total+=row["compressed_identity"]["bytes"]
        need(total<=A.TOTAL_CAP and compressed_total<=A.TOTAL_CAP,"SELECTED_RESTORATION_TOTAL")
        destination=evidence/name if name.startswith("observations/") else export/name
        proofs[name]=inflate_member(A,repo,row,destination,read_git)
        if name.startswith("observations/"):
            original=read_regular(destination,A.METADATA_TRANSPORT_LIMITS["receipt_bytes"])
            A.authenticate(original,expected[name],"whole embedded observation")
            observations[name[len("observations/"):]]={"identity":expected[name],
                                                       "complete_utf8":original.decode("utf-8",errors="strict")}
    current=A.metadata_runtime_observations(I,source,bridge,custody,observations)
    receipt={"schema":"p196.metadata-input.gzip-Git-restoration.v1",
        "status":"RESTORED_EXACT_CURRENT95_METADATA","reader":self_pin,"profile":profile_pin,
        "binding":A.identity(binding_raw),"Root_DATA_adoption":A.identity(adoption_raw),
        "custody":custody["custody"],"candidate":custody["candidate"],"catalog":custody["catalog"],
        "typed_tree":custody["custody"]["tree"],"catalog_files":custody["catalog_files"],
        "catalog_parts":custody["catalog_parts"],"selected_gzip_members":proofs,
        "complete_observations":observations,"runtime_observation":current,"original_requests":0,
        "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0}
    receipt_raw=I.encoded(receipt)
    need(len(receipt_raw)<=A.METADATA_TRANSPORT_LIMITS["receipt_bytes"],"COMPLETE_RECEIPT_CAP")
    A.metadata_restoration_receipt(I,profile,profile_pin,binding_raw,adoption_raw,bridge,source,
                                   custody,selected,receipt_raw)
    write_new(export/"transport.json",receipt_raw,A.METADATA_TRANSPORT_LIMITS["receipt_bytes"])
    need({p.name for p in export.iterdir()}==A.METADATA_FILES|{"receipts","transport.json","transport-catalog.json"}
         and {p.name for p in (export/"receipts").iterdir()}==A.METADATA_RECEIPTS,
         "EXACT_RESTORED_METADATA_FILE_DOMAIN")
    return receipt

def run(args):
    sys.dont_write_bytecode=True
    root=Path(args.inputs).resolve(strict=True)
    A=load_adapter(root,args.adapter_sha256)
    I,E,L=A.load_libraries(root)
    I.install_limits()
    raw=read_regular(args.profile,1048576)
    need(hashlib.sha256(raw).hexdigest()==args.profile_sha256,"EXACT_READER_PROFILE")
    binding_raw=read_regular(args.binding,1048576)
    need(hashlib.sha256(binding_raw).hexdigest()==args.binding_sha256,"EXACT_READER_INPUT_BINDING")
    adoption_raw=read_regular(args.input_adoption,4194304)
    profile=I.parsed(raw);profile_pin=A.identity(raw)
    need(profile.get("input_kind")=="metadata-owner-composition"
         and profile.get("limits")==A.LIMITS,"EXACT_METADATA_READER_KIND_AND_LIMITS")
    selection,source=A.metadata_source(I,root,profile,{"bytes":0,"files":0})
    files,receipts,adoption,bridge=A.metadata_data_scope(I,profile,profile_pin,binding_raw,adoption_raw,source)
    self_pin=identity(read_regular(Path(__file__),262144))
    receipt=restore(A,I,Path(args.repo),Path(args.out),profile,profile_pin,binding_raw,adoption_raw,
                    source,files,receipts,bridge,self_pin=self_pin)
    print(json.dumps({"status":receipt["status"],"Root_DATA_adoption":receipt["Root_DATA_adoption"],
        "custody":receipt["custody"],"restored_metadata":len(files),"selected_records":34,
        "native_acceptance":None},sort_keys=True))
    return 0

def main():
    parser=argparse.ArgumentParser()
    for name in ("repo","inputs","adapter-sha256","profile","profile-sha256","binding",
                 "binding-sha256","input-adoption","out"):
        parser.add_argument("--"+name,required=True)
    args=parser.parse_args()
    try:
        return run(args)
    except BaseException as exc:
        print(json.dumps({"schema":"p196.metadata-input.gzip-Git-failure.v1","status":"FAILED",
            "exception":type(exc).__name__,"message":str(exc)[:4096],"actual_acceptance":None,
            "original_requests":0,"repository_mutated":False,"git_objects_created":False,
            "refs_changed":False,"native_commands":0},sort_keys=True),file=sys.stderr)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)

if __name__=="__main__":
    raise SystemExit(main())
