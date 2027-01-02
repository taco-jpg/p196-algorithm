#!/usr/bin/env python3
"""Materialize the complete native inventory already observed by the origin run."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess

def require(value,message):
    if not value:raise ValueError(message)
def pin(data):return {'bytes':len(data),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'sha256':hashlib.sha256(data).hexdigest()}
def strict(raw):
    def unique(pairs):
        out={}
        for k,v in pairs:require(k not in out,'Duplicate JSON key');out[k]=v
        return out
    return json.loads(raw.decode('utf8'),object_pairs_hook=unique)
def git(root,args):
    env={**os.environ,'GIT_TERMINAL_PROMPT':'0','GIT_NO_REPLACE_OBJECTS':'1'}
    result=subprocess.run(['git','-c','protocol.allow=never','-C',str(root),*args],env=env,capture_output=True,timeout=120,check=True)
    require(len(result.stdout)<=67108864 and len(result.stderr)<=1048576,'Bounded Git observation')
    return result.stdout
def observe(root):
    require(git(root,['status','--porcelain=v1','-z','--untracked-files=all'])==b'','Clean checkout')
    require(git(root,['for-each-ref','--format=%(refname)','refs/replace'])==b'','No replacement refs')
    return {'commit':git(root,['rev-parse','HEAD']).decode().strip(),'tree':git(root,['rev-parse','HEAD^{tree}']).decode().strip(),'refs':pin(git(root,['for-each-ref','--format=%(refname) %(objectname)']))}
def parse(raw,sized):
    parts=raw.split(b'\0');require(parts[-1]==b'','Complete NUL stream')
    out={}
    for record in parts[:-1]:
        header,name=record.split(b'\t',1);tokens=header.split()
        require(len(tokens)==(4 if sized else 3),'Exact native header')
        mode,kind,blob=tokens[:3];path=name.decode('utf8')
        require(mode in (b'100644',b'100755') and kind==b'blob' and re.fullmatch(b'[0-9a-f]{40}',blob),'Ordinary native leaf')
        require(path and not path.startswith('/') and '\\' not in path and all(x and x not in ('.','..','.git') for x in path.split('/')) and not any(ord(x)<32 or ord(x)==127 for x in path),'Exact safe UTF8 path')
        require(path not in out,'No duplicate native leaf')
        row={'mode':mode.decode(),'type':'blob','git_blob':blob.decode()}
        if sized:
            require(re.fullmatch(b'0|[1-9][0-9]*',tokens[3]) is not None,'Exact nonnegative native size')
            row['bytes']=int(tokens[3])
        out[path]=row
    return out
def reconstruct(rows):
    directories={'':{}}
    for path,row in rows.items():
        components=path.split('/');name=components.pop();directory='/'.join(components)
        directories.setdefault(directory,{})[name]=(row['mode'],'blob',row['git_blob'])
        while components:
            components.pop();directories.setdefault('/'.join(components),{})
    for directory in sorted(directories,key=lambda x:(-len(x.split('/')),-len(x),x)):
        entries=directories[directory]
        ordered=sorted(entries,key=lambda x:x.encode()+ (b'/' if entries[x][1]=='tree' else b'\0'))
        body=b''.join(entries[n][0].lstrip('0').encode()+b' '+n.encode()+b'\0'+bytes.fromhex(entries[n][2]) for n in ordered)
        sha=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
        if directory:
            parts=directory.split('/');name=parts.pop();parent='/'.join(parts)
            require(name not in directories[parent],'No file/directory collision')
            directories[parent][name]=('040000','tree',sha)
        else:return sha,len(directories)
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--source',required=True);parser.add_argument('--ci',required=True);parser.add_argument('--binding',required=True);parser.add_argument('--binding-sha256',required=True);parser.add_argument('--output',required=True);args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864));resource.setrlimit(resource.RLIMIT_CPU,(600,600))
    raw=Path(args.binding).read_bytes();require(hashlib.sha256(raw).hexdigest()==args.binding_sha256,'Selected Root binding')
    binding=strict(raw)
    require(binding['schema']=='p196.canonical-inventory.Root-binding.v1' and binding['status']=='ROOT_SELECTED_COMPLETE_READ_ONLY_INVENTORY','Genuine observational scope')
    require(pin(Path(__file__).read_bytes())==binding['collector'],'Exact selected collector')
    source=Path(args.source).resolve();ci=Path(args.ci).resolve();out=Path(args.output).resolve()
    require(not out.exists() and out!=source and source not in out.parents and out!=ci and ci not in out.parents,'Fresh external output')
    require(os.environ.get('GITHUB_REPOSITORY')=='taco-jpg/p196-algorithm' and os.environ.get('GITHUB_REF')=='refs/heads/organization/synthetic-migration-fixtures-01','Selected workflow repository and branch')
    require(os.environ.get('GITHUB_RUN_NUMBER')==str(binding['expected_run_number']) and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','Selected run and attempt')
    before=observe(source);ci_before=observe(ci)
    require({k:before[k] for k in ('commit','tree')}=={k:binding['source'][k] for k in ('commit','tree')},'Exact selected source')
    require(ci_before['commit']==os.environ.get('GITHUB_SHA'),'Exact executing CI commit')
    require([line.split(b' ',1)[1].decode() for line in git(ci,['cat-file','-p','HEAD']).split(b'\n\n',1)[0].splitlines() if line.startswith(b'parent ')]==binding['expected_ci_parents'],'Exact ordered CI parents')
    plain=git(source,['ls-tree','-r','-z','--full-tree','HEAD'])
    sized=git(source,['ls-tree','-r','-z','-l','--full-tree','HEAD'])
    require(pin(plain)==binding['previous_native_observation'],'Exact previously measured complete stream')
    a=parse(plain,False);b=parse(sized,True)
    require(len(a)==len(b)==binding['source']['files'],'Exact complete inventory count')
    require(a=={p:{k:r[k] for k in ('mode','type','git_blob')} for p,r in b.items()},'Sized and original streams agree completely')
    tree,directories=reconstruct(b);require(tree==binding['source']['tree'],'Full native root reconstructed from all leaves')
    after=observe(source);ci_after=observe(ci);require(before==after and ci_before==ci_after,'Both source and controls unchanged')
    inventory=(json.dumps(b,ensure_ascii=False,separators=(',',':'),sort_keys=True)+'\n').encode()
    require(len(inventory)<=100663296,'Existing complete inventory bound')
    out.mkdir();(out/'tracked_tree_records.bin').write_bytes(plain);(out/'sized_tree_records.bin').write_bytes(sized);(out/'current_inventory.json').write_bytes(inventory)
    receipt={'schema':'p196.canonical-inventory.complete-receipt.v1','status':'PASS_COMPLETE_NATIVE_INVENTORY','Root_binding':pin(raw),'collector':binding['collector'],'source_before':before,'source_after':after,'ci_before':ci_before,'ci_after':ci_after,'run_id':int(os.environ['GITHUB_RUN_ID']),'run_number':int(os.environ['GITHUB_RUN_NUMBER']),'attempt':1,'job':os.environ['GITHUB_JOB'],'files':len(b),'directories':directories,'reconstructed_tree':tree,'outputs':{'tracked_tree_records.bin':pin(plain),'sized_tree_records.bin':pin(sized),'current_inventory.json':pin(inventory)},'source_mutations':False,'native_Lean_acceptance':None,'manifest_adoption':False}
    (out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
if __name__=='__main__':main()
