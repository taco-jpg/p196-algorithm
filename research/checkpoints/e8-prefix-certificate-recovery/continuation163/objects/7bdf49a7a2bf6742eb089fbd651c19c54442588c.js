function ReviewSeamDiagnosticCollector(B,h,m,H,G) {
 const checks=[]; const check=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const get=p=>B[p.git_blob],read=p=>JSON.parse(get(p));
 for(const e of m.primary){check("body "+e.key,typeof get(e.pin)==="string");check("identity "+e.key,eq(G.textPin(get(e.pin)),e.pin));}
 check("41 bodies",m.primary.length===41&&new Set(m.primary.map(e=>e.pin.git_blob)).size===41);
 check("3035929 bytes",m.primary.reduce((n,e)=>n+e.pin.bytes,0)===3035929);
 const inv=read(h.exact_inverse),p=get(h.publisher),w=get(h.workflow),bp=get(h.baseline.publisher),bw=get(h.baseline.workflow);
 for(const [kind,cur,base] of [["publisher",p,bp],["workflow",w,bw]]){
  let f=base;const stages=[];
  for(const g of inv[kind]){const positions=[];let at=0;while((at=f.indexOf(g.before,at))!==-1){positions.push(at);at+=g.before.length;}
   const after=positions.map((x,i)=>x+i*(g.after.length-g.before.length));
   check(kind+" forward complete positions "+g.name,positions.length===g.count&&eq(positions,g.before_positions_utf16));
   check(kind+" independently derived inverse positions "+g.name,eq(after,g.after_positions_utf16));
   stages.push({g,after});f=f.split(g.before).join(g.after);
  }check(kind+" whole forward",f===cur);
  let r=cur;for(const {g,after} of stages.reverse())for(const at of [...after].reverse()){check(kind+" inverse selected occurrence "+g.name+" "+at,r.slice(at,at+g.after.length)===g.after);r=r.slice(0,at)+g.before+r.slice(at+g.after.length);}
  check(kind+" whole inverse",r===base);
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
 for(const k of ["class_region","archive_loop"]){const r=api[k];check(k+" selected unchanged region",k==="archive_loop" ? r.baseline.body===r.current.body && r.current.header.trim()==="for aid in (18034230672, 18033282057):" : r.baseline.text===r.current.text);for(const [side,s]of[["baseline",bp],["current",p]]){const x=r[side];check(k+side,s.slice(x.start_utf16,x.end_utf16)===x.text&&eq(G.textPin(x.text),x.pin));}}

 const wi=read(h.whole_inputs),wf=wi.expected_additions.find(x=>x.key==="workflow"),pub=wi.expected_additions.find(x=>x.key==="publisher");
 check("physical workflow",wf.path===h.workflow_path&&wf.git_blob===h.workflow.git_blob&&p.includes('WORKFLOW = "'+wf.path+'"')&&w.includes("      - "+wf.path+"\n"));
 check("physical publisher guards",pub.path===h.publisher_path&&pub.git_blob===h.publisher.git_blob&&w.includes("assert p.stat().st_size == "+h.publisher.bytes)&&w.includes(h.publisher.sha256));
 const ids=h.originals.map(x=>x.id);check("exact receipt first",eq(ids,[18034230672,18033282057])&&p.includes("for aid in (18034230672, 18033282057):"));
 for(const x of h.originals)check("original tuple "+x.id,p.includes(x.id+": ("+x.bytes+', "'+x.sha256+'", "'+x.label+'")'));
 const t=read(h.producer.terminal);check("actual producer tuple",t.head===h.producer.head&&t.run===h.producer.run&&t.job===h.producer.job&&t.attempt===1&&t.run_metadata.status==="completed"&&t.run_metadata.conclusion==="failure");
 for(const x of ["os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})","resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))","resource.setrlimit(resource.RLIMIT_CPU, (600, 600))","signal.setitimer(signal.ITIMER_REAL, 1200)","PART = 4 * 1024**2","MAX_EXPANDED = 512 * 1024**2","MAX_MEMBER = 64 * 1024**2","assert 0 < len(infos) <= 10000",'assert path in ("/git/blobs", "/git/trees")','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'])check("runtime "+x,p.includes(x));
 for(const x of ["timeout-minutes: 30","1260s python3","ast.parse(p.read_text(encoding='utf-8'))","persist-credentials: false","sparse-checkout-cone-mode: false","PYTHONOPTIMIZE: '0'"])check("workflow "+x,w.includes(x));
 check("opaque whole preserved before ZIP inspection",p.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<p.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 check("directory saved before guards",p.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<p.indexOf("assert 0 < len(infos) <= 10000"));
 check("no-ref/no-proof controls",w.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"));

 const d=read(h.diagnostic_binding),term=read(h.producer.terminal);
 check("exact failed producer and diagnostic scope",eq(d.producer,h.producer)&&d.actualSeam625===null&&d.diagnosis_not_inferred===true&&d.current_df79_adapter_not_selected===true);
 check("selected original metadata matches terminal",h.originals.every(x=>term.originals.some(y=>y.id===x.id&&y.bytes===x.bytes&&y.sha256===x.sha256&&y.selected)));
 check("incomplete carrier excluded",h.excluded.id===18033233935&&h.excluded.selected===false&&!p.includes("18033233935"));
 check("producer ownlog consumed",h.producer_ownlog.status==="CONSUMED_FOREVER_NO_REQUEST");
 check("failed producer exact assertions retained",p.includes('original["conclusion"] == "failure"')&&p.includes('jobs["jobs"][0]["conclusion"] == "failure"'));
 for(const [key,value]of Object.entries({command_record:"evidence/intake-fixed-after622.json",stdout:"evidence/intake-fixed-after622.stdout.log",stderr:"evidence/intake-fixed-after622.stderr.log",phase_record:"evidence/intake.json"}))check("diagnostic evidence "+key,d.goal[key]===value);
 check("no success or625 assumption",d.goal.require_successful_intake===false&&d.goal.require_actual625===false&&d.goal.require_packed_transport===false&&d.goal.collect_every_safe_member===true);
 const wrapper=get(h.producer.wrapper),pw=get(h.producer.workflow_body);
 for(const x of d.full_function_regions)check("full producer function "+x.name,wrapper.slice(x.start_utf16,x.end_utf16)===x.text&&eq(G.textPin(x.text),x.pin));
 for(const key of ["upload_region","actual_receipt_region"]){const x=d[key];check("full producer workflow "+key,pw.slice(x.start_utf16,x.end_utf16)===x.text&&eq(G.textPin(x.text),x.pin));}
 check("fixedROOT161",h.fixed_parent.commit==="0d98851b3c15eaf7e7cf277aeb4182a2afe6cee8"&&h.fixed_parent.tree==="189b200ebe10258638ab2aad342bae9c5a835547"&&h.candidate.parent===h.fixed_parent.commit);
 return{schema:"p196.e8.seam-diagnostic-root-independent-controls.v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,count:checks.length,failures:checks.filter(c=>!c.pass),compiler_calls:0,original_requests:0,ref_writes:0,actualSeam625:null,diagnosis:null};
}
