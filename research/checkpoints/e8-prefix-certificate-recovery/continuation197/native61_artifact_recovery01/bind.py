from pathlib import Path, PurePosixPath
import argparse, hashlib, json, os, re, shutil, subprocess, zipfile
def pb(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def pin(p):
 assert p.is_file() and not p.is_symlink(),str(p)
 return pb(p.read_bytes())
def save(p,o):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(o,indent=2,sort_keys=True)+"\n")
def safe(n):
 p=PurePosixPath(n);assert n and not p.is_absolute() and ".." not in p.parts and "." not in p.parts
 return p
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);a=ap.parse_args()
 root=Path(a.root).resolve();ctl=root/"controls";c=json.loads((ctl/"CONTROL.json").read_bytes());work=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
 for n,v in c["files"].items():assert Path(n).name==n and pin(ctl/n)==v,n
 ev=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes());an=c["packet_path"]+"/ACTIVATION.json";raw=(work/an).read_bytes();act=json.loads(raw)
 assert os.environ["GITHUB_REPOSITORY"]==c["repository"] and os.environ["GITHUB_REF"]=="refs/heads/"+c["branch"]
 assert os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 assert ev["created"] is False and ev["deleted"] is False and ev["forced"] is False
 def git(*args):return subprocess.check_output(["git","-C",str(work),*args],timeout=60)
 head=os.environ["GITHUB_SHA"];parent=git("rev-parse","HEAD^").decode().strip()
 assert git("rev-parse","HEAD").decode().strip()==head and parent==act["preparation_commit"]==ev["before"]
 assert act["control"]==pin(ctl/"CONTROL.json") and act["workflow"]==pin(work/c["workflow_path"])
 assert act["recovery_id"]==c["recovery_id"] and act["branch"]==c["branch"]
 assert ev["head_commit"]["message"]==c["activation_message"] and git("show","-s","--format=%B","HEAD").decode().strip()==c["activation_message"]
 assert git("diff-tree","--no-commit-id","--name-only","-r","HEAD").decode().splitlines()==[an]
 out=root/"evidence/preentry";assert not (out/"ACTIVATION_BOUND.json").exists();out.mkdir(parents=True,exist_ok=True)
 for ref,name in [(head,"activation.commit"),(parent,"preparation.commit")]:
  b=git("cat-file","commit",ref);assert hashlib.sha1(b"commit "+str(len(b)).encode()+b"\0"+b).hexdigest()==ref;(out/name).write_bytes(b)
  if ref==parent:
   headers,message=b.split(b"\n\n",1)
   parents=[line.split(b" ",1)[1].decode() for line in headers.splitlines() if line.startswith(b"parent ")]
   assert parents==[c["preparation_parent"]] and message.decode().strip()==c["preparation_message"]
 (out/"ACTIVATION.json").write_bytes(raw)
 save(out/"ACTIVATION_BOUND.json",{"status":"EXACT_DATA_ONLY_ACTIVATION_BOUND","head":head,"parent":parent,"run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":1,"control":pin(ctl/"CONTROL.json"),"workflow":act["workflow"],"activation":pb(raw),"recovery_id":act["recovery_id"]})
 print(json.dumps({"status":"BOUND","head":head}),flush=True);return
if __name__=="__main__":main()
