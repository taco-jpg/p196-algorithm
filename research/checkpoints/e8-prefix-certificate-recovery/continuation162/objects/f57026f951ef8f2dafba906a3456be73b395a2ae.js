function ReviewLeading716Collector(B,h,m,H,G) {
 const checks=[]; const check=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const get=p=>B[p.git_blob],read=p=>JSON.parse(get(p));
 for(const e of m.primary){check("body "+e.key,typeof get(e.pin)==="string");check("identity "+e.key,eq(G.textPin(get(e.pin)),e.pin));}
 check("37 bodies",m.primary.length===37&&new Set(m.primary.map(e=>e.pin.git_blob)).size===37);
 check("2706179 bytes",m.primary.reduce((n,e)=>n+e.pin.bytes,0)===2706179);
 const inv=read(h.exact_inverse),p=get(h.publisher),w=get(h.workflow),bp=get(h.baseline.publisher),bw=get(h.baseline.workflow);
 for(const [kind,cur,base] of [["publisher",p,bp],["workflow",w,bw]]){
  let f=base;for(const g of inv[kind]){check(kind+" forward count "+g.name,f.split(g.before).length-1===g.count);f=f.split(g.before).join(g.after);}check(kind+" whole forward",f===cur);
  let r=cur;for(const g of [...inv[kind]].reverse()){check(kind+" inverse count "+g.name,r.split(g.after).length-1===g.count);r=r.split(g.after).join(g.before);}check(kind+" whole inverse",r===base);
 }
 check("9 groups 12 regions",inv.publisher.length===9&&inv.publisher.reduce((n,g)=>n+g.count,0)===12);
 check("5 groups 14 regions",inv.workflow.length===5&&inv.workflow.reduce((n,g)=>n+g.count,0)===14);
 function spans(s){const ls=s.match(/[^\n]*\n|[^\n]+$/g)||[],out=[],starts=[];let offset=0;for(const l of ls){starts.push(offset);offset+=l.length;}
  for(let i=0;i<ls.length;i++){const m=/^( *)def (\w+)\(/.exec(ls[i]);if(!m)continue;let j=i+1;while(j<ls.length&&(!ls[j].trim()||ls[j].match(/^ */)[0].length>m[1].length))j++;
   out.push({name:m[2],header:ls[i].replace(/\n$/,""),definition:s.slice(starts[i],j<ls.length?starts[j]:s.length),start:starts[i],end:j<ls.length?starts[j]:s.length});}return out;}
 const a=spans(bp),b=spans(p),api=read(h.full_API);check("11 independently extracted definitions",a.length===11&&b.length===11&&api.definitions.length===11);
 let bodies=0,headers=0;const changed=[];
 for(let i=0;i<b.length;i++){check("name "+i,a[i].name===b[i].name&&api.definitions[i].name===b[i].name);
  for(const [side,x] of [["baseline",a[i]],["current",b[i]]]){const d=api.definitions[i][side];check("header "+side+x.name,d.header===x.header);check("complete body "+side+x.name,d.definition===x.definition);check("coordinates "+side+x.name,d.definition_start_utf16===x.start&&d.definition_end_utf16===x.end);}
  if(a[i].header===b[i].header)headers++;if(a[i].definition===b[i].definition)bodies++;else changed.push(b[i].name);
 }check("11 headers unchanged",headers===11);check("10 bodies unchanged only main changed",bodies===10&&eq(changed,["main"]));
 for(const k of ["class_region","archive_loop"]){const r=api[k];check(k+" selected unchanged region",k==="archive_loop" ? r.baseline.body===r.current.body && r.current.header.trim()==="for aid in (18034720738, 18033143397):" : r.baseline.text===r.current.text);for(const [side,s]of[["baseline",bp],["current",p]]){const x=r[side];check(k+side,s.slice(x.start_utf16,x.end_utf16)===x.text&&eq(G.textPin(x.text),x.pin));}}

 const wi=read(h.whole_inputs),wf=wi.expected_additions.find(x=>x.key==="workflow"),pub=wi.expected_additions.find(x=>x.key==="publisher");
 check("physical workflow",wf.path===h.workflow_path&&wf.git_blob===h.workflow.git_blob&&p.includes('WORKFLOW = "'+wf.path+'"')&&w.includes("      - "+wf.path+"\n"));
 check("physical publisher guards",pub.path===h.publisher_path&&pub.git_blob===h.publisher.git_blob&&w.includes("assert p.stat().st_size == "+h.publisher.bytes)&&w.includes(h.publisher.sha256));
 const ids=h.originals.map(x=>x.id);check("exact receipt first",eq(ids,[18034720738,18033143397])&&p.includes("for aid in (18034720738, 18033143397):"));
 for(const x of h.originals)check("original tuple "+x.id,p.includes(x.id+": ("+x.bytes+', "'+x.sha256+'", "'+x.label+'")'));
 const t=read(h.producer.terminal);check("actual producer tuple",t.head===h.producer.head&&t.run===h.producer.run&&t.job===h.producer.job&&t.attempt===1&&t.run_metadata.status==="completed"&&t.run_metadata.conclusion==="success");
 for(const x of ["os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})","resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))","resource.setrlimit(resource.RLIMIT_CPU, (600, 600))","signal.setitimer(signal.ITIMER_REAL, 1200)","PART = 4 * 1024**2","MAX_EXPANDED = 512 * 1024**2","MAX_MEMBER = 64 * 1024**2","assert 0 < len(infos) <= 10000",'assert path in ("/git/blobs", "/git/trees")','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'])check("runtime "+x,p.includes(x));
 for(const x of ["timeout-minutes: 30","1260s python3","ast.parse(p.read_text(encoding='utf-8'))","persist-credentials: false","sparse-checkout-cone-mode: false","PYTHONOPTIMIZE: '0'"])check("workflow "+x,w.includes(x));
 check("opaque whole preserved before ZIP inspection",p.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<p.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 check("directory saved before guards",p.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<p.indexOf("assert 0 < len(infos) <= 10000"));
 check("no-ref/no-proof controls",w.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"));

 const scope=read(h.source_scope),req=read(h.required101),src=get(h.source);
 check("one module two endpoints",scope.module_count===1&&scope.endpoint_count===2&&scope.public_types.length===2&&scope.target_order.length===1);
 for(const x of scope.public_types)check("complete public type "+x.name,src.includes(x.header)&&eq(G.textPin(x.header),x.pin));
 check("full101 records",req.count===101&&Object.keys(req.records).length===101&&eq(scope.required_records_copy,req.records));
 check("single Crop623",scope.accepted_parent_pairs===623&&scope.accepted_input.kind==="ACTUAL_CROP623"&&scope.accepted_input.map.git_blob==="7381d875a11e393d1f8d9784acedc30916167d6c"&&scope.accepted_input.kind==="ACTUAL_CROP623");
 check("source unchanged no admission claim",eq(scope.source,h.source)&&scope.native_theorem_admission===null&&scope.compiler_repetition===false&&scope.accepted_proof_repetition===false&&scope.no_source_changes===true);
 check("ROOT160 sole parent",h.fixed_parent.commit==="d527cab7d5a259d2805ed09b6b8d0aa059540ed9"&&h.fixed_parent.tree==="937f822862ab84362dec465dbe94636dc751f393"&&h.candidate.sole_parent===h.fixed_parent.commit);
 return{schema:"p196.e8.leading716-native02-collector-root-independent-controls.v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,count:checks.length,failures:checks.filter(c=>!c.pass),compiler_calls:0,original_requests:0,ref_writes:0,native_theorem_admission:null};
}
