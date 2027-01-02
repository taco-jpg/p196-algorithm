#!/usr/bin/env python3
"""Read-only finite native history; no source compilation or archive requests."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess

BASE = 'd044830bb7f2f13ccb4d6e7464d893defe43b9ec'
BASE_TREE = '4bc860a68af7dd0aa06f97e2a68cc9a6de2c812f'
TARGET = 'c5618937904040b9c93fa60519789bd2e1f90ee3'
TARGET_TREE = 'd0344caa1851071cf5420af50a584087baab7bb3'
COMMITS = 663
LIMITS = dict(address_space=8589934592, stack=67108864, cpu_seconds=600,
              git_seconds=120, git_stdout=67108864, git_stderr=1048576,
              file_bytes=100663296, evidence_bytes=2147483648,
              evidence_files=4096, pack_bytes=524288, inventory_paths=200000)
SHA = re.compile(r'[0-9a-f]{40}')

def require(value, message):
    if not value:
        raise ValueError(message)

def object_id(kind, raw):
    return hashlib.sha1(kind.encode()+b' '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def pin(raw):
    return dict(bytes=len(raw), git_blob=object_id('blob', raw), sha256=hashlib.sha256(raw).hexdigest())

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'))+'\n').encode()

def strict(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    return json.loads(raw.decode('utf8'), object_pairs_hook=unique,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError('Nonfinite JSON constant '+x)))

def safe_path(raw):
    name = raw.decode('utf8') if isinstance(raw, bytes) else raw
    require(isinstance(name, str) and name and not name.startswith('/') and '\\' not in name
            and all(x and x not in ('.', '..', '.git') for x in name.split('/'))
            and not any(ord(x)<32 or ord(x)==127 for x in name), 'Exact safe UTF8 path')
    return name

def git(root, args, data=None):
    env = {**os.environ, 'GIT_TERMINAL_PROMPT':'0', 'GIT_NO_REPLACE_OBJECTS':'1', 'GIT_OPTIONAL_LOCKS':'0'}
    result = subprocess.run(['git', '-c', 'protocol.allow=never', '-C', str(root), *args],
                            input=data, env=env, capture_output=True, timeout=LIMITS['git_seconds'], check=True)
    require(len(result.stdout)<=LIMITS['git_stdout'] and len(result.stderr)<=LIMITS['git_stderr'],
            'Bounded Git observation')
    return result.stdout

def observe(root):
    require(git(root, ['status','--porcelain=v1','-z','--untracked-files=all'])==b'', 'Clean checkout')
    require(git(root, ['for-each-ref','--format=%(refname)','refs/replace'])==b'', 'No replacement refs')
    return dict(commit=git(root, ['rev-parse','HEAD']).decode().strip(),
                tree=git(root, ['rev-parse','HEAD^{tree}']).decode().strip(),
                refs=pin(git(root, ['for-each-ref','--format=%(refname) %(objectname)'])))

def parse_inventory(raw, sized):
    parts=raw.split(b'\0'); require(parts[-1]==b'', 'Complete NUL stream')
    out={}
    for record in parts[:-1]:
        header, name=record.split(b'\t',1); tokens=header.split()
        require(len(tokens)==(4 if sized else 3), 'Exact native header')
        mode, kind, blob=tokens[:3]; path=safe_path(name)
        require(mode in (b'100644',b'100755') and kind==b'blob' and re.fullmatch(b'[0-9a-f]{40}',blob),
                'Ordinary native leaf')
        require(path not in out, 'No duplicate native leaf')
        row=dict(mode=mode.decode(), type='blob', git_blob=blob.decode())
        if sized:
            require(re.fullmatch(b'0|[1-9][0-9]*',tokens[3]), 'Exact nonnegative native size')
            row['bytes']=int(tokens[3])
        out[path]=row
    require(len(out)<=LIMITS['inventory_paths'], 'Finite observed inventory bound')
    return out

def native_commit(sha, raw):
    require(SHA.fullmatch(sha) and object_id('commit',raw)==sha, 'Complete native commit identity')
    header=raw.split(b'\n\n',1)[0].splitlines()
    trees=[x[5:].decode() for x in header if x.startswith(b'tree ')]
    parents=[x[7:].decode() for x in header if x.startswith(b'parent ')]
    require(len(trees)==1 and SHA.fullmatch(trees[0]) and all(SHA.fullmatch(x) for x in parents),
            'Literal commit tree and parent headers')
    return dict(sha=sha, tree=trees[0], parents=parents, native_bytes=len(raw),
                raw_base64=base64.b64encode(raw).decode())

def batch_objects(root, ids, expected_kind):
    require(ids and len(ids)==len(set(ids)) and all(SHA.fullmatch(x) for x in ids), 'Exact object batch')
    raw=git(root, ['cat-file','--batch'], (''.join(x+'\n' for x in ids)).encode()); offset=0; out=[]
    for sha in ids:
        end=raw.index(b'\n', offset); fields=raw[offset:end].split(); offset=end+1
        require(len(fields)==3 and fields[0].decode()==sha and fields[1].decode()==expected_kind
                and re.fullmatch(b'0|[1-9][0-9]*', fields[2]), 'Exact batch object header')
        size=int(fields[2]); body=raw[offset:offset+size]; offset+=size
        require(len(body)==size and raw[offset:offset+1]==b'\n', 'Complete batch object body')
        offset+=1; require(object_id(expected_kind,body)==sha, 'Native object hash')
        out.append(body)
    require(offset==len(raw), 'No trailing batch bytes')
    return out

def sizes(root, ids, cache):
    missing=sorted(set(ids)-cache.keys())
    for start in range(0,len(missing),4096):
        subset=missing[start:start+4096]
        raw=git(root, ['cat-file','--batch-check=%(objectname) %(objecttype) %(objectsize)'],
                (''.join(x+'\n' for x in subset)).encode())
        lines=raw.splitlines(); require(len(lines)==len(subset), 'Complete size batch')
        for sha,line in zip(subset,lines):
            fields=line.split()
            require(len(fields)==3 and fields[0].decode()==sha and fields[1]==b'blob'
                    and re.fullmatch(b'0|[1-9][0-9]*',fields[2]), 'Exact typed blob size')
            cache[sha]=int(fields[2])

def parse_diff(raw, cache):
    require(raw==b'' or raw.endswith(b'\0'), 'Complete raw diff stream')
    fields=raw.split(b'\0')[:-1] if raw else []
    require(len(fields)%2==0, 'One exact path per no-renames diff row')
    result=[]; seen=set()
    for i in range(0,len(fields),2):
        header=fields[i].split(); path=safe_path(fields[i+1])
        require(len(header)==5 and header[0].startswith(b':'), 'Exact raw diff header')
        bm,am,bh,ah,status=header; bm=bm[1:]
        require(bm in (b'000000',b'100644',b'100755') and am in (b'000000',b'100644',b'100755')
                and re.fullmatch(b'[0-9a-f]{40}',bh) and re.fullmatch(b'[0-9a-f]{40}',ah)
                and status in (b'A',b'M',b'D') and path not in seen, 'Ordinary distinct A/M/D row')
        seen.add(path)
        def side(mode,blob):
            if mode==b'000000':
                require(blob==b'0'*40, 'Absent side has zero object'); return None
            sha=blob.decode(); require(sha in cache, 'Authenticated native blob size')
            return dict(mode=mode.decode(),type='blob',git_blob=sha,bytes=cache[sha])
        before=side(bm,bh); after=side(am,ah)
        require((status==b'A' and before is None and after is not None) or
                (status==b'D' and before is not None and after is None) or
                (status==b'M' and before is not None and after is not None and before!=after),
                'Exact operation kind')
        result.append(dict(path=path,kind=status.decode(),before=before,after=after))
    return result

class NativeTree:
    def __init__(self, inventory):
        self.rows={p:dict(r) for p,r in inventory.items()}; self.dirs={'':{}}; self.ids={}; self.raw={}
        for path,row in self.rows.items():
            components=safe_path(path).split('/'); name=components.pop(); directory='/'.join(components)
            require(name not in self.dirs.setdefault(directory,{}), 'Distinct leaf')
            self.dirs[directory][name]=(row['mode'],'blob',row['git_blob'])
            while components:
                components.pop(); self.dirs.setdefault('/'.join(components),{})
        self.refresh(set(self.dirs))

    def refresh(self, changed):
        for directory in sorted(changed,key=lambda x:(-x.count('/'),-len(x),x)):
            entries=self.dirs[directory]
            if directory and not entries:
                del self.dirs[directory]; self.ids.pop(directory,None)
                parent,_,name=directory.rpartition('/')
                if self.dirs[parent].get(name,(None,None))[1]=='tree': self.dirs[parent].pop(name)
                continue
            ordered=sorted(entries,key=lambda n:n.encode()+ (b'/' if entries[n][1]=='tree' else b'\0'))
            body=b''.join(entries[n][0].lstrip('0').encode()+b' '+n.encode()+b'\0'+bytes.fromhex(entries[n][2]) for n in ordered)
            sha=object_id('tree',body); self.ids[directory]=sha
            require(sha not in self.raw or self.raw[sha]==body, 'Tree identity consistency'); self.raw[sha]=body
            if directory:
                parent,_,name=directory.rpartition('/')
                require(name not in self.dirs[parent] or self.dirs[parent][name][1]=='tree', 'No leaf/directory collision')
                self.dirs[parent][name]=('040000','tree',sha)

    def apply(self, operations, inverse=False):
        changed={''}; selected=set()
        for op in operations:
            path=safe_path(op['path']); require(path not in selected,'No duplicate operation'); selected.add(path)
            before,after=(op['after'],op['before']) if inverse else (op['before'],op['after'])
            require(self.rows.get(path)==before, 'Exact complete leaf preimage')
            if before is None: require(path not in self.rows, 'Exact absent preimage')
            parent,_,name=path.rpartition('/')
            if after is None:
                del self.rows[path]; del self.dirs[parent][name]
            else:
                self.rows[path]=dict(after)
                self.dirs.setdefault(parent,{})[name]=(after['mode'],'blob',after['git_blob'])
            directory=parent
            while True:
                changed.add(directory); self.dirs.setdefault(directory,{})
                if not directory: break
                directory=directory.rpartition('/')[0]
        self.refresh(changed)
        require(len(self.rows)<=LIMITS['inventory_paths'],'Finite inventory throughout history')
        return sorted(changed)

class Delivery:
    def __init__(self, root):
        require(not root.exists(),'Fresh output domain'); root.mkdir(parents=True)
        self.root=root; self.outputs={}; self.total=0
    def write(self,name,raw):
        safe_path(name); require(name not in self.outputs and len(raw)<=LIMITS['file_bytes'],'Unique bounded evidence file')
        require(self.total+len(raw)<=LIMITS['evidence_bytes'] and len(self.outputs)<LIMITS['evidence_files'],
                'Complete evidence resource envelope')
        p=self.root/name; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(raw)
        require(p.read_bytes()==raw,'Complete local evidence write/readback')
        self.outputs[name]=pin(raw); self.total+=len(raw); return self.outputs[name]
    def packs(self,stem,rows):
        buf=bytearray(); part=0; result=[]
        for row in rows:
            raw=encoded(row); require(len(raw)<=LIMITS['file_bytes'],'Bounded complete record')
            if buf and len(buf)+len(raw)>LIMITS['pack_bytes']:
                name=f'{stem}/{part:04}.jsonl'; result.append(dict(path=name,**self.write(name,bytes(buf)))); part+=1; buf.clear()
            buf.extend(raw)
        if buf:
            name=f'{stem}/{part:04}.jsonl'; result.append(dict(path=name,**self.write(name,bytes(buf))))
        return result

def metadata_rows(raw, base, base_tree, target, target_tree, count):
    value=strict(raw)
    require(value['schema']=='p196.latest663.complete-compare-metadata.v1' and value['base']==base
            and value['target']==target and value['total_commits']==count,'Exact selected metadata envelope')
    rows=value['commits']
    require(isinstance(rows,list) and len(rows)==count,'Exact finite commit count')
    previous=base; seen={base}
    for row in rows:
        require(set(row)=={'sha','tree','parents'} and SHA.fullmatch(row['sha']) and SHA.fullmatch(row['tree'])
                and row['sha'] not in seen and row['parents']==[previous], 'Exact ordered one-parent metadata domain')
        seen.add(row['sha']); previous=row['sha']
    require(rows[-1]['sha']==target and rows[-1]['tree']==target_tree and SHA.fullmatch(base_tree),
            'Exact endpoint metadata')
    return rows

def complete_inventory(source, commit, expected_tree, prefix, delivery):
    plain=git(source,['ls-tree','-r','-z','--full-tree',commit])
    sized=git(source,['ls-tree','-r','-z','-l','--full-tree',commit])
    a=parse_inventory(plain,False); b=parse_inventory(sized,True)
    require(a=={p:{k:r[k] for k in ('mode','type','git_blob')} for p,r in b.items()},
            'Both complete native streams agree')
    tree=NativeTree(b); require(tree.ids['']==expected_tree,'Complete native inventory root')
    delivery.write(prefix+'/plain.bin',plain); delivery.write(prefix+'/sized.bin',sized)
    delivery.write(prefix+'/inventory.json',encoded(b))
    return tree

def collect(source, rows, base, base_tree, target, target_tree, delivery):
    exact=[base]+[r['sha'] for r in rows]
    commits=[]
    for start in range(0,len(exact),128):
        ids=exact[start:start+128]
        commits.extend(native_commit(h,b) for h,b in zip(ids,batch_objects(source,ids,'commit')))
    require(commits[0]['tree']==base_tree, 'Exact native base tree')
    for expected, actual in zip(rows,commits[1:]):
        require(expected=={k:actual[k] for k in ('sha','tree','parents')}, 'Every native tree and ordered parent equals selected metadata')
    observed=git(source,['rev-list','--reverse','--topo-order',base+'..'+target]).decode().splitlines()
    require(observed==[x['sha'] for x in rows],'Complete native finite ancestry, without side branches or missing commits')
    delivery.packs('native-commits',commits)
    current=complete_inventory(source,base,base_tree,'base',delivery)
    endpoint=complete_inventory(source,target,target_tree,'target',delivery)
    size_cache={r['git_blob']:r['bytes'] for r in current.rows.values()}
    for r in endpoint.rows.values():
        require(r['git_blob'] not in size_cache or size_cache[r['git_blob']]==r['bytes'],'Consistent endpoint blob sizes')
        size_cache[r['git_blob']]=r['bytes']
    initial={p:dict(r) for p,r in current.rows.items()}
    edge_rows=[]; raw_diffs=[]; lexical=[]; previous=base; previous_tree=base_tree
    totals={'A':0,'M':0,'D':0}; all_paths=set(); all_versions=set()
    for number,row in enumerate(rows,1):
        raw=git(source,['diff-tree','--raw','-z','--no-renames','--no-commit-id','-r','--abbrev=40',previous,row['sha']])
        raw_fields=raw.split(b'\0')[:-1] if raw else []
        require(len(raw_fields)%2==0, 'Complete raw diff pairs before size lookup')
        wanted=[]
        for header in raw_fields[::2]:
            fields=header.split(); require(len(fields)==5,'Exact raw header before size lookup')
            for value in fields[2:4]:
                require(re.fullmatch(b'[0-9a-f]{40}',value),'Exact raw blob selector')
                if value!=b'0'*40:wanted.append(value.decode())
        sizes(source,wanted,size_cache); operations=parse_diff(raw,size_cache)
        before_dirs=dict(current.ids); changed=current.apply(operations)
        require(current.ids['']==row['tree'],'Every complete forward native root')
        after_dirs={p:current.ids.get(p) for p in changed}
        current.apply(operations,True)
        require(current.ids['']==previous_tree,'Every complete inverse native root')
        current.apply(operations)
        require(current.ids['']==row['tree'],'Reapplied exact forward root')
        directory_rows=[dict(path=p,before=before_dirs.get(p),after=after_dirs[p]) for p in changed]
        edge_rows.append(dict(edge=number,before=dict(commit=previous,tree=previous_tree),
                              after=dict(commit=row['sha'],tree=row['tree']), operations=operations,
                              directories=directory_rows, raw_diff=pin(raw), inverse_checked=True))
        raw_diffs.append(dict(edge=number,identity=pin(raw),raw_base64=base64.b64encode(raw).decode()))
        for op in operations:
            totals[op['kind']]+=1; all_paths.add(op['path'])
            for side in ('before','after'):
                if op[side] is not None:
                    q=op[side]; all_versions.add((op['path'],q['mode'],q['git_blob'],q['bytes']))
            if op['path'].startswith('lean/') or 'registry' in op['path'].lower():
                lexical.append(dict(edge=number,commit=row['sha'],operation=op))
        previous=row['sha']; previous_tree=row['tree']
        if number%50==0:print(json.dumps(dict(event='CLOSED_NATIVE_EDGES',edges=number,files=len(current.rows))),flush=True)
    require(current.rows==endpoint.rows,'Complete endpoint inventory equals all chronological transitions')
    for sha,body in endpoint.raw.items():
        require(sha not in current.raw or current.raw[sha]==body,'Endpoint native tree body correspondence')
        current.raw[sha]=body
    tree_ids=sorted(current.raw)
    provider_rows=[]
    for start in range(0,len(tree_ids),256):
        ids=tree_ids[start:start+256]
        for sha,body in zip(ids,batch_objects(source,ids,'tree')):
            require(body==current.raw[sha],'Every native directory object equals reconstructed complete body')
            provider_rows.append(dict(sha=sha,bytes=len(body),sha256=hashlib.sha256(body).hexdigest(),
                                      raw_base64=base64.b64encode(body).decode()))
    delivery.packs('native-trees',provider_rows)
    delivery.packs('edges',edge_rows); delivery.packs('raw-diffs',raw_diffs)
    delivery.packs('lean-and-registry-events',lexical)
    changes=[]
    for path in sorted(set(initial)|set(endpoint.rows)):
        before=initial.get(path); after=endpoint.rows.get(path)
        if before!=after:changes.append(dict(path=path,kind='A' if before is None else 'D' if after is None else 'M',before=before,after=after))
    delivery.write('endpoint_changes.json',encoded(changes))
    delivery.write('typed_blob_sizes.json',encoded(size_cache))
    return dict(edges=len(edge_rows),native_commits=len(commits),native_trees=len(tree_ids),
                base_files=len(initial),target_files=len(endpoint.rows),operations=totals,
                changed_paths=len(all_paths),path_versions=len(all_versions),
                endpoint_operations=len(changes),lexical_lean_and_registry_events=len(lexical),
                native_blob_bodies_acquired=False,all_forward_inverse_roots=True,
                complete_base_tree=base_tree,complete_target_tree=target_tree)

def main():
    parser=argparse.ArgumentParser()
    for flag in ('source','ci','binding','binding-sha256','metadata','output'):parser.add_argument('--'+flag,required=True)
    args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(LIMITS['address_space'],LIMITS['address_space']))
    resource.setrlimit(resource.RLIMIT_STACK,(LIMITS['stack'],LIMITS['stack']))
    resource.setrlimit(resource.RLIMIT_CPU,(LIMITS['cpu_seconds'],LIMITS['cpu_seconds']))
    binding_raw=Path(args.binding).read_bytes()
    require(hashlib.sha256(binding_raw).hexdigest()==args.binding_sha256,'Externally selected genuine Root binding')
    binding=strict(binding_raw)
    require(binding['schema']=='p196.latest663.Root-read-only-history-binding.v1'
            and binding['status']=='ROOT_SELECTED_FINITE_READ_ONLY_HISTORY','Exact read-only authority scope')
    require(binding['collector']==pin(Path(__file__).read_bytes()) and binding['limits']==LIMITS,'Selected implementation and unchanged resource limits')
    metadata_raw=Path(args.metadata).read_bytes()
    require(binding['metadata']==pin(metadata_raw),'Selected whole finite comparison metadata')
    require(binding['interval']==dict(base=BASE,base_tree=BASE_TREE,target=TARGET,target_tree=TARGET_TREE,commits=COMMITS),
            'Only the exact frozen interval')
    require(type(binding['expected_run_number']) is int and binding['expected_run_number']==1
            and binding['original_Actions_requests']==0 and binding['source_mutations'] is False
            and binding['ref_mutations'] is False,'One read-only first-run scope')
    parents=binding['expected_ci_parents']
    require(isinstance(parents,list) and 1<=len(parents)<=2 and len(parents)==len(set(parents))
            and all(isinstance(x,str) and SHA.fullmatch(x) for x in parents),'Exact ordered CI parent selection')
    require(os.environ.get('GITHUB_REPOSITORY')=='taco-jpg/p196-algorithm'
            and os.environ.get('GITHUB_REF')=='refs/heads/organization/synthetic-migration-fixtures-01'
            and os.environ.get('GITHUB_RUN_NUMBER')=='1' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1',
            'Exact existing branch and first attempt')
    source=Path(args.source).resolve(); ci=Path(args.ci).resolve(); out=Path(args.output).resolve()
    require(source!=ci and source not in ci.parents and ci not in source.parents
            and out!=source and source not in out.parents and out!=ci and ci not in out.parents,'Disjoint source, controls and fresh evidence')
    before=observe(source); ci_before=observe(ci)
    require(before['commit']==TARGET and before['tree']==TARGET_TREE,'Exact frozen source checkout')
    require(ci_before['commit']==os.environ.get('GITHUB_SHA'),'Actual executing CI commit')
    actual_ci=native_commit(ci_before['commit'],git(ci,['cat-file','commit','HEAD']))
    require(actual_ci['parents']==parents,'Literal native CI parent headers, independent of shallow graph')
    rows=metadata_rows(metadata_raw,BASE,BASE_TREE,TARGET,TARGET_TREE,COMMITS)
    delivery=Delivery(out)
    delivery.write('Root_binding.json',binding_raw); delivery.write('selected_metadata.json',metadata_raw)
    result=collect(source,rows,BASE,BASE_TREE,TARGET,TARGET_TREE,delivery)
    after=observe(source); ci_after=observe(ci)
    require(before==after and ci_before==ci_after,'Both source and controls remain completely unchanged')
    receipt=dict(schema='p196.latest663.complete-native-history-receipt.v1',status='PASS_FINITE_NATIVE_HISTORY',
                 Root_binding=pin(binding_raw),collector=binding['collector'],metadata=binding['metadata'],limits=LIMITS,
                 run_id=int(os.environ['GITHUB_RUN_ID']),run_number=1,attempt=1,job=os.environ['GITHUB_JOB'],
                 source_before=before,source_after=after,ci_before=ci_before,ci_after=ci_after,
                 counts=result,outputs=delivery.outputs.copy(),output_bytes=delivery.total,
                 source_mutations=False,ref_mutations=False,original_Actions_requests=0,
                 current_Lean_acceptance=None,manifest_admission=False)
    delivery.write('receipt.json',encoded(receipt))
    print(json.dumps(dict(status=receipt['status'],counts=result,receipt=delivery.outputs['receipt.json'],
                          evidence_files=len(delivery.outputs),evidence_bytes=delivery.total)),flush=True)

if __name__=='__main__':main()
