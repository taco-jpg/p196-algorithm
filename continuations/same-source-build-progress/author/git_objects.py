import os, pathlib, subprocess
from p196_io import REPO, identity

def git(args, data=None, timeout=180, env=None):
    r=subprocess.run(['git','-c','http.sslCAInfo=/opt/codex/browser-runtime/acs-proxy-ca-bundle.pem',*args],cwd=REPO,input=data,capture_output=True,timeout=timeout,env=env)
    if r.returncode: raise RuntimeError((args,r.returncode,r.stderr.decode(errors='replace')))
    return r.stdout

def write_blob(raw):
    sha=git(['hash-object','-w','--stdin'],raw).decode().strip()
    assert sha==identity(raw)['git_blob']
    return sha

def make_tree(entries):
    root={}
    for path,entry in entries.items():
        assert path and not path.startswith('/') and not any(p in ('','..','.') for p in path.split('/'))
        node=root
        parts=path.split('/')
        for part in parts[:-1]:
            assert part not in node or isinstance(node[part],dict)
            node=node.setdefault(part,{})
        assert parts[-1] not in node
        node[parts[-1]]=(entry['mode'],entry.get('type','blob'),entry.get('sha',entry.get('git_blob')))
    def build(node):
        rows=[]
        for name,v in node.items():
            if isinstance(v,dict): rows.append(('040000','tree',build(v),name))
            else: rows.append((*v,name))
        raw=b''.join((m+' '+t+' '+h+'\t'+n).encode()+b'\0' for m,t,h,n in rows)
        return git(['mktree','-z','--missing'],raw).decode().strip()
    return build(root)

def list_tree(tree):
    raw=git(['ls-tree','-r','-z',tree]); out={}
    for row in raw.split(b'\0'):
        if not row: continue
        head,path=row.split(b'\t',1);mode,kind,sha=head.decode().split()
        out[path.decode()]={'mode':mode,'type':kind,'sha':sha}
    return out

def create_commit(tree,parents,message):
    args=['commit-tree',tree]
    for parent in parents:
        git(['cat-file','-e',parent+'^{commit}'])
        args+=['-p',parent]
    return git(args,(message.rstrip()+'\n').encode()).decode().strip()

def remote_head(branch):
    ref='refs/heads/'+branch
    rows=git(['ls-remote','origin',ref]).decode().splitlines()
    assert len(rows)==1 and rows[0].split()[1]==ref
    return rows[0].split()[0]
