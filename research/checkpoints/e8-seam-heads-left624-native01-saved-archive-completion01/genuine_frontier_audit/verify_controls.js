function controlReview(i,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),j=k=>JSON.parse(i[k].text);
 function ck(check,pass,detail){checks.push({check,result:pass?"PASS":"FAIL",...(detail===undefined?{}:{detail})});if(!pass)throw Error(check);}
 for(const[k,v]of Object.entries(i))ck("input "+k,eq(G.textPin(v.text),v.pin),v.pin.git_blob);
 const src=i.publisher.text,base=i.baseline_publisher.text,wf=i.workflow.text,c=j("config"),packet=j("packet");
 function derive(oldText,newText,d,label){
  ck(label+" pinned endpoints",eq(d.baseline,G.textPin(oldText))&&eq(d.source||d.workflow,G.textPin(newText)));let s=oldText,regions=0;
  for(const[k,g]of d.groups.entries()){ck(label+" intermediate old "+k,eq(G.textPin(s),g.before_full));ck(label+" exact region cardinalities "+k,g.count>0&&g.count===g.positions_before.length&&g.count===g.positions_after.length);let out="",end=0;for(let n=0;n<g.count;n++){const at=g.positions_before[n];ck(label+" old span "+k+"/"+n,at>=end&&s.slice(at,at+g.before.length)===g.before);out+=s.slice(end,at);ck(label+" new offset "+k+"/"+n,out.length===g.positions_after[n]);out+=g.after;end=at+g.before.length;regions++;}s=out+s.slice(end);ck(label+" intermediate new "+k,eq(G.textPin(s),g.after_full));}
  ck(label+" full forward",s===newText);
  for(let k=d.groups.length-1;k>=0;k--){const g=d.groups[k];for(let n=g.count-1;n>=0;n--){const at=g.positions_after[n];ck(label+" inverse span "+k+"/"+n,s.slice(at,at+g.after.length)===g.after);s=s.slice(0,at)+g.before+s.slice(at+g.after.length);}ck(label+" inverse whole "+k,eq(G.textPin(s),g.before_full));}
  ck(label+" full inverse",s===oldText);return{groups:d.groups.length,regions};
 }
 const sd=derive(base,src,j("inverse"),"publisher"),wd=derive(i.baseline_workflow.text,wf,j("workflow_inverse"),"workflow");
 function extract(text){
  const lines=text.split("\n"),offsets=[];let at=0;for(const line of lines){offsets.push(at);at+=line.length+1;}const output=[];
  for(let n=0;n<lines.length;n++){const m=lines[n].match(/^( *)(def|class) ([A-Za-z_]\w*)[^\n]*: *$/);if(!m)continue;const indent=m[1].length;let stop=n+1;while(stop<lines.length){const line=lines[stop];if(line.trim()&&line.match(/^ */)[0].length<=indent)break;stop++;}const header=lines[n],definition=lines.slice(n,stop).join("\n").trimEnd();output.push({name:m[3],kind:m[2],indent,header,header_pin:G.textPin(header),definition,definition_pin:G.textPin(definition),start_utf16:offsets[n],end_utf16:offsets[n]+definition.length});}return output;
 }
 const old=extract(base),now=extract(src),api=j("API");
 ck("old12 current13 inventory",old.length===12&&now.length===13&&api.definitions.length===12&&api.added.length===1);
 let unchanged=0;
 for(const x of old){const y=now.find(z=>z.name===x.name&&z.indent===x.indent),r=api.definitions.find(z=>z.name===x.name&&z.indent===x.indent);ck("API old whole "+x.name,eq(r.baseline,x));ck("API current whole "+x.name,eq(r.current,y));ck("unchanged header "+x.name,x.header===y.header&&r.header_unchanged===true);const same=x.definition===y.definition;ck("complete body scope "+x.name,same===!["request","download","main","add"].includes(x.name)&&r.body_unchanged===same);if(same)unchanged++;}
 ck("exact added pinned_json",eq(api.added[0],now.find(x=>x.name==="pinned_json")));
 ck("eight complete definitions unchanged",unchanged===8);
 const body=n=>now.find(x=>x.name===n).definition,dl=body("download"),pj=body("pinned_json"),req=body("request"),main=body("main"),add=body("add"),oldMain=old.find(x=>x.name==="main").definition;
 ck("only local archive reconstruction",!/\brequest\s*\(|urllib|https?:|\.open\s*\(/.test(dl)&&dl.includes("p.read_bytes()"));
 ck("all original-artifact GETs and redirects forbidden",req.includes('assert not path.startswith("/actions/artifacts/") and not redirect'));
 ck("only immutable POST destinations",req.includes('assert path in ("/git/blobs", "/git/trees")'));
 ck("single guarded network opener",src.match(/opener\.open\(/g)?.length===1&&!src.includes("urlopen(")&&!src.includes("redirect=True"));
 for(const s of ['not rel.is_absolute()','".." not in rel.parts','"." not in rel.parts','rel.as_posix() == relative','not p.is_symlink()','stat.S_ISREG(p.stat().st_mode)','p.resolve().is_relative_to(root)'])ck("metadata path guard "+s,pj.includes(s));
 ck("metadata identity before decode",pj.indexOf('len(raw) == binding["bytes"] and sha(raw) == binding["sha256"]')<pj.indexOf("return json.loads(raw)"));
 ck("exact manifest shape and recompression flag",dl.includes('set(manifest) == {"artifact_id", "archive_bytes", "archive_sha256", "parts", "recompression"}')&&dl.includes('manifest["recompression"] is False')&&dl.includes("(size + PART - 1) // PART"));
 for(const s of ['part["path"] == expected_path and part["offset"] == len(data)','0 < part["bytes"] <= PART','len(data) + part["bytes"] <= size','len(raw) == part["bytes"] and sha(raw) == part["sha256"]','git_blob(raw) == part["git_blob_sha"]','len(data) == size and sha(data) == digest','not p.is_symlink()','stat.S_ISREG(p.stat().st_mode)','p.resolve().is_relative_to(root)'])ck("local part guard "+s,dl.includes(s));
 ck("initial receipt and limits before metadata in try",main.indexOf("    save()\n")<main.indexOf("resource.setrlimit")&&main.indexOf("resource.setrlimit")<main.indexOf("    try:\n")&&main.indexOf("    try:\n")<main.indexOf("reuse = pinned_json")&&main.indexOf("existing = pinned_json")<main.indexOf("current = request("));
 const resource=s=>s.slice(s.indexOf("    os.sched_setaffinity"),s.indexOf("    started = time.monotonic()"));
 ck("all resource code unchanged",resource(main)===resource(oldMain));
 for(const s of ['resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'])ck("resource ceiling "+s,main.includes(s));
 const failure=s=>s.slice(s.indexOf("    except BaseException as error:"));
 ck("unchanged failure receipt and token disposal",failure(main)===failure(oldMain)&&failure(main).includes('status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"')&&failure(main).includes("error_type=type(error).__name__")&&failure(main).includes("TOKEN = None"));
 const archive=s=>s.slice(s.indexOf("        for aid in (18025166445, 18024723114):"),s.indexOf('        STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"'));
 ck("complete archive loop byte exact",archive(src).replace('        assert STATE["skipped_existing_paths"] == len(EXISTING_DB) and STATE["original_downloads"] == 0\n',"")===archive(base));
 ck("raw preservation before extraction",archive(src).indexOf("            flush()\n")<archive(src).indexOf("with zipfile.ZipFile"));
 ck("directory preservation before size caps",archive(src).indexOf('STATE.setdefault("archive_directories", [])')<archive(src).indexOf("assert 0 < len(infos) <= 10000"));
 ck("caps 512MiB expanded 64MiB member 4MiB parts",src.includes("MAX_EXPANDED = 512 * 1024**2")&&src.includes("MAX_MEMBER = 64 * 1024**2")&&src.includes("PART = 4 * 1024**2"));
 ck("existing skip requires full exact byte identity",add.indexOf("h = sha(data); oid = git_blob(data)")<add.indexOf("if path in EXISTING_DB")&&add.includes('assert expected == {"git_blob": oid, "sha256": h, "bytes": len(data)}'));
 ck("known blob use requires full exact byte identity",add.includes('assert expected["git_blob"] == oid and expected["sha256"] == h and expected["bytes"] == len(data)')&&add.indexOf('entry["sha"] = oid')>add.indexOf('assert expected["git_blob"]'));
 ck("path scope uniqueness preserved",add.includes('assert path.startswith(PREFIX + "/") and path not in seen_paths')&&add.includes("seen_paths.add(path)"));
 ck("successful existing coverage mandatory",main.includes('assert STATE["skipped_existing_paths"] == len(EXISTING_DB) and STATE["original_downloads"] == 0'));
 ck("original producer and job actual failure guards",main.includes('original["status"] == "completed" and original["conclusion"] == "failure"')&&main.includes('jobs["jobs"][0]["conclusion"] == "failure"')&&main.includes('prior["total_count"] == len(prior["workflow_runs"]) == 1'));
 ck("fixed original source and collector ancestry",c.original_producer.head==="158193ee57fee4472df947fefac906bbdc97c206"&&c.original_producer.run===52231191277&&c.original_producer.job===161519185786&&c.baseline.run===52237261594&&c.baseline.conclusion==="failure");
 ck("workflow exact source integrity guard",wf.includes("p.stat().st_size == 19010")&&wf.includes(i.publisher.pin.sha256));
 ck("workflow source-only final guard",wf.includes("assert r['original_downloads']==0 and r['saved_archive_parts']==28")&&wf.includes("assert r['skipped_existing_paths']==1242")&&wf.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"));
 ck("workflow bounded receipt preservation",wf.includes("timeout --signal=TERM --kill-after=30s 1260s python3")&&wf.includes("persist-credentials: false")&&wf.includes("sparse-checkout-cone-mode: false")&&wf.includes("if: always()")&&wf.includes("if-no-files-found: error"));
 ck("selected identities and historical correction",eq(packet.subject.publisher,i.publisher.pin)&&eq(packet.subject.workflow,i.workflow.pin)&&packet.peer_prepublication_correction.prior_publisher.git_blob==="140e958ec43f4f3982a2a0db9399416007a0d24a"&&packet.actual_admission===null&&packet.proof_calls===0);
 return{schema:"p196.e8.seam-saved-completion.independent-control-checks.v1",status:"PASS",check_count:checks.length,checks,source_derivation:sd,workflow_derivation:wd,headers:12,unchanged_definitions:8,added:["pinned_json"],source_changes_requested:[],runtime_calls:0};
}
