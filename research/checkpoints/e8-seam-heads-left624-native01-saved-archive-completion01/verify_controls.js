function verify(i,G,defs){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 function pin(t,p,n){ck(n+" full byte identity",eq(G.textPin(t),p));}
 function derivative(base,current,d,label){
  let s=base;pin(s,d.baseline,label+" baseline");
  for(const [k,g]of d.groups.entries()){
   pin(s,g.before_full,label+" intermediate before "+k);ck(label+" positions "+k,g.count===g.positions_before.length&&g.count===g.positions_after.length);
   let out="",cursor=0;
   for(let j=0;j<g.count;j++){const p=g.positions_before[j];ck(label+" old span "+k+"/"+j,p>=cursor&&s.slice(p,p+g.before.length)===g.before);out+=s.slice(cursor,p);ck(label+" new offset "+k+"/"+j,out.length===g.positions_after[j]);out+=g.after;cursor=p+g.before.length;}
   out+=s.slice(cursor);s=out;pin(s,g.after_full,label+" intermediate after "+k);
  }
  ck(label+" complete forward",s===current);
  for(let k=d.groups.length-1;k>=0;k--){const g=d.groups[k];for(let j=g.count-1;j>=0;j--){const p=g.positions_after[j];ck(label+" reverse span "+k+"/"+j,s.slice(p,p+g.after.length)===g.after);s=s.slice(0,p)+g.before+s.slice(p+g.after.length);}pin(s,g.before_full,label+" reverse full "+k);}
  ck(label+" complete inverse",s===base);
 }
 derivative(i.baselinePublisher,i.publisher,JSON.parse(i.sourceDerivation),"publisher");
 derivative(i.baselineWorkflow,i.workflow,JSON.parse(i.workflowDerivation),"workflow");
 const c=JSON.parse(i.config),api=JSON.parse(i.API),reuse=JSON.parse(i.reuse),existing=JSON.parse(i.existing),tree=JSON.parse(i.partialMetadata);
 const bd=defs(i.baselinePublisher),nd=defs(i.publisher);
 ck("twelve historical definitions",bd.length===12);ck("one added pinned_json",nd.length===13&&nd.filter(x=>!bd.some(y=>x.name===y.name&&x.indent===y.indent)).map(x=>x.name).join()==="pinned_json");
 for(const x of bd){const y=nd.find(z=>z.name===x.name&&z.indent===x.indent),row=api.definitions.find(z=>z.name===x.name&&z.indent===x.indent);ck("unchanged header "+x.name,x.header===y.header);ck("exact API baseline "+x.name,eq(row.baseline,x));ck("exact API current "+x.name,eq(row.current,y));ck("declared whole-body scope "+x.name,(x.definition===y.definition)===!["request","download","main","add"].includes(x.name));}
 const by=n=>nd.find(x=>x.name===n).definition,req=by("request"),dl=by("download"),main=by("main"),add=by("add"),pj=by("pinned_json");
 ck("download contains no network call",!/\brequest\(|urllib|https?:|open\(/.test(dl));
 ck("artifact and redirect GET forbidden",req.includes('assert not path.startswith("/actions/artifacts/") and not redirect'));
 ck("POST restricted to immutable blobs and trees",req.includes('assert path in ("/git/blobs", "/git/trees")'));
 ck("pinned JSON length and SHA before decode",pj.indexOf('assert len(raw) == binding["bytes"] and sha(raw) == binding["sha256"]')<pj.indexOf("return json.loads(raw)"));
 ck("metadata failure receipt ordering",main.indexOf("    save()\n")<main.indexOf("resource.setrlimit")&&main.indexOf("    try:\n")<main.indexOf("reuse = pinned_json")&&main.indexOf("reuse = pinned_json")<main.indexOf('current = request('));
 for(const s of ['resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2'])ck("unchanged limit "+s,i.publisher.includes(s)&&i.baselinePublisher.includes(s));
 const archive=s=>s.slice(s.indexOf("        for aid in (18025166445, 18024723114):"),s.indexOf('        STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"'));
 ck("original complete archive loop unchanged",archive(i.publisher).replace('        assert STATE["skipped_existing_paths"] == len(EXISTING_DB) and STATE["original_downloads"] == 0\n',"")===archive(i.baselinePublisher));
 ck("actual member hash precedes either reuse",add.indexOf("h = sha(data); oid = git_blob(data)")<add.indexOf("if path in EXISTING_DB")&&add.indexOf("if path in EXISTING_DB")<add.indexOf("if oid in REUSE_DB"));
 ck("exact existing identity equality",add.includes('assert expected == {"git_blob": oid, "sha256": h, "bytes": len(data)}'));
 ck("exact known blob identity equality",add.includes('assert expected["git_blob"] == oid and expected["sha256"] == h and expected["bytes"] == len(data)'));
 ck("complete reuse map count",reuse.count===1942&&Object.keys(reuse.records).length===1942);
 ck("complete existing path count",existing.count===1242&&Object.keys(existing.files).length===1242&&existing.graft===c.graft.sha);
 for(const[sha,r]of Object.entries(reuse.records))ck("published blob identity "+sha,sha===r.git_blob&&/^[a-f0-9]{64}$/.test(r.sha256)&&Number.isInteger(r.bytes)&&r.bytes>=0);
 const tm=tree.recursive||tree.metadata||tree.tree||tree;const rawEntries=Array.isArray(tm)?tm:tm.tree;ck("actual subtree metadata complete",Array.isArray(rawEntries));const files=new Map(rawEntries.filter(x=>x.type==="blob").map(x=>[c.graft.path+"/"+x.path,x]));
 for(const[path,r]of Object.entries(existing.files)){const t=files.get(path);ck("exact retained leaf "+path,t?.sha===r.git_blob&&t.size===r.bytes&&reuse.records[r.git_blob]?.sha256===r.sha256&&reuse.records[r.git_blob]?.bytes===r.bytes);}
 const paths=JSON.parse(i.workflowDerivation).checkout;
 ck("exact33 checkout paths",paths.length===33&&new Set(paths.map(x=>x.path)).size===33);
 const sparse=i.workflow.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0].trim().split("\n").map(x=>x.trim().slice(1));
 ck("literal checkout sequence",eq(sparse,paths.map(x=>x.path)));
 let parts=0;
 for(const [name,body]of [["receiptParts",i.receiptParts],["dataParts",i.dataParts]]){
  const m=JSON.parse(body),bound=c.archives.find(x=>x.id===m.artifact_id);pin(body,bound.parts,name);ck(name+" whole original identity",m.archive_bytes===bound.bytes&&m.archive_sha256===bound.sha256&&m.recompression===false);let offset=0;
  for(const[k,p]of m.parts.entries()){ck(name+" exact part "+k,p.offset===offset&&p.path===c.graft.path+"/original_archives/"+m.artifact_id+"/part-"+String(k).padStart(3,"0")+".bin"&&p.bytes>0&&p.bytes<=4194304&&existing.files[p.path]?.git_blob===p.git_blob_sha&&existing.files[p.path]?.sha256===p.sha256&&paths.some(x=>x.path===p.path&&x.pin.git_blob===p.git_blob_sha&&x.pin.bytes===p.bytes));offset+=p.bytes;parts++;}
  ck(name+" complete saved range",offset===bound.bytes);
 }
 ck("all28 saved parts",parts===28);
 ck("workflow current publisher digest",i.workflow.includes(G.textPin(i.publisher).sha256)&&i.workflow.includes("p.stat().st_size == "+G.textPin(i.publisher).bytes));
 ck("workflow zero original final guard",i.workflow.includes("assert r['original_downloads']==0 and r['saved_archive_parts']==28")&&i.workflow.includes("assert r['skipped_existing_paths']==1242"));
 ck("failed39MB Depth2 reuse present",reuse.records["77d4b9c604011a623affcb3ddaec82def6758778"]?.bytes===39635184);
 return{schema:"p196.e8.seam-saved-completion-author-checks.v1",status:"PASS",checks,check_count:checks.length,failures:[],original_downloads:0,opaque_reads:0,runtime_calls:0,actual_admission:null};
}
