function reviewOwner356Complete(input) {
 const component=(function reviewReservedN4Spatial(records) {
const U=eval("(function(){const sha256=function sha256Text(s) {\n const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}\n const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);\n const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\n const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));\n for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}\n let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}\n return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}\n  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");}\n  function pin(s){const p=sha256(s);return {...p,git_blob:sha1(\"blob \"+p.bytes+\"\\0\"+s)};}\n  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}\n  function compact(s){return s.replace(/\\s+/g,\"\");}\n  function occurrences(s,t){return s.split(t).length-1;}\n  function replaceOne(scope,s,a,b){check(scope,\"unique patch origin \"+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}\n  function declarations(s) {\n    const matches=[...s.matchAll(/^(private\\s+)?(theorem|def)\\s+([A-Za-z0-9_'.]+)/gm)], out={};\n    for(let n=0;n<matches.length;n++){\n      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;\n      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;\n      const text=s.slice(start,end).trimEnd()+\"\\n\";let depth=0,eq=-1;\n      for(let i=m[0].length;i<text.length;i++){const c=text[i];if(\"([{\".includes(c))depth++;else if(\")]}\".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===\":=\"&&(m[2]===\"def\"||/^:=\\s*by\\b/.test(text.slice(i)))){eq=i;break;}}\n      if(eq<0)throw Error(\"No top-level assignment \"+m[3]);\n      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};\n    }return out;\n  }\n  function args(header,name){\n    let p=header.indexOf(name)+name.length,a=[];\n    while(p<header.length){while(/\\s/.test(header[p]||\"\"))p++;if(!\"({[\".includes(header[p]||\"\\0\"))break;const st=p,open=header[p],close={\"(\":\")\",\"{\":\"}\",\"[\":\"]\"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(\":\");if(colon<0)throw Error(\"Missing typed binder\");a.push(...inner.slice(0,colon).trim().split(/\\s+/));}\n    return a;\n  }\nreturn {declarations,pin,args};})()");
const expected={"index":{"bytes":20335,"sha256":"2d8e7181929175602d3a6c262d940128303a4076ebe7f97b3034b58105041bf8","git_blob":"ac150631557f7d9a255a2260036ad383f2dc2d64"},"controller":{"bytes":54115,"sha256":"91b838509e98b582e3bc1d11a0fa71a65457ed11bdbe946d3c3e59045d739170","git_blob":"89d0c96efd1e209c5730eb9c564379dda5c1ba97"},"scope":{"bytes":69996,"sha256":"921e7edafd23c5da898352aabebf3f92dba41b00393a5bafb2574523533a6913","git_blob":"6ee47fc6b84f1a0c56f1e8ae58479d2b570e7ab3"},"binding":{"bytes":2846,"sha256":"77ef2f8a99b02044c593a358fd0743c6650138528229b6b737e1ab6156b40160","git_blob":"973283f4606bcb7d4e2788973b01876f6d3e08b3"},"inverse":{"bytes":957463,"sha256":"42f5c5dec26bc626288aa6d9dc656b28212d6dcde2d7fec938ec1f1175cee671","git_blob":"294163c9f052f9ee4204151347613f7d216b91b9"},"inputs":{"bytes":4289228,"sha256":"6a237019ed007cd2720bec8faecedfb2887b72944246820d1bc93e55800ce72f","git_blob":"e74f3a1c850a7b1ee41b449e9ec8d16186e42214"},"verifier":{"bytes":20121,"sha256":"f67af4f8c92bbe0016e9ece60d3e65b990edbe4d334cd548d59cc1163f346691","git_blob":"5ce037bcaad6b3b048708da7bcb0dadf290c6de9"},"checks":{"bytes":36185,"sha256":"c533c5b92a5e4203903ced389e5c12da14240912095e9abe52ceb728d065c999","git_blob":"fdd7c9cd3cc60473e707c8d2ef30143a3a39b297"}};

 const checks=[],spans=[],fixtures=[];
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.computed_git_blob});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const equal=(a,b)=>stable(a)===stable(b);
 const check=(name,pass,evidence)=>{const r={name,pass:pass===true};if(evidence!==undefined)r.evidence=evidence;checks.push(r);};
 const includes=(name,raw,parts)=>check(name,parts.every(p=>raw.includes(p)),parts);
 const count=(s,t)=>s.split(t).length-1;
 for(const[k,p]of Object.entries(expected)){
  if(typeof records[k]!=="string")throw Error("Missing complete immutable record "+k);
  check("independently fetched whole record "+k,equal(U.pin(records[k]),p),p);
 }
 const input=JSON.parse(records.inputs),index=JSON.parse(records.index),scope=JSON.parse(records.scope),
  binding=JSON.parse(records.binding),inverse=JSON.parse(records.inverse),authorExpected=JSON.parse(records.checks);
 const file=n=>{const f=input.files.find(x=>x.path===n);if(!f)throw Error("Missing payload "+n);return f;};
 const evidence=n=>{const e=input.evidence.find(x=>x.name===n);if(!e)throw Error("Missing context "+n);return e;};
 const baseline=JSON.parse(evidence("reviewed_baseline_input").body);
 const oldFile=n=>baseline.files.find(x=>x.path===n);
 const contract=JSON.parse(file("Contract.json").body),api=JSON.parse(file("API.json").body);
 const controller=records.controller,oldController=oldFile("fresh2.py").body;
 const engine=file("helpers/standalone_gate.py").body,exporter=file("helpers/export_stage_bytes.py").body;
 const parentRoot=JSON.parse(baseline.native_parent.root),parentPeer=JSON.parse(baseline.native_parent.peer),parentAcceptance=JSON.parse(baseline.native_parent.acceptance);
 for(const f of input.files)check("independent payload digest "+f.path,equal(U.pin(f.body),norm(f.record)),norm(f.record));
 for(const e of input.evidence)check("independent authority digest "+e.name,equal(U.pin(e.body),norm(e.record)),norm(e.record));
 check("input utility independently pinned",U.pin(input.utility.body).git_blob==="61094a018a439ca09337395e61977ffd1612c009");
 check("source-only no Python or native claim",input.python_executed===false&&input.python_AST_executed===false&&input.Lean_executed===false&&input.provider_requests===0&&input.ref_mutations===0);
 check("current controller equals independently read raw",file("fresh2.py").body===controller);
 check("current scope equals independently read raw",file("scope.json").body===records.scope);
 check("current null binding equals independently read raw",file("run-binding.inactive.json").body===records.binding);
 check("whole inverse equals independently read raw",JSON.stringify(input.inverse,null,2)+"\n"===records.inverse);
 check("index selects all thirteen current bodies",index.selected_runtime.length===10&&input.files.length===13&&index.publication_files_excluding_index===19&&index.publication_files_including_index===20);
 for(const f of input.files){
  const p=index.publication_files.find(x=>x.path===index.directory+"/"+f.path);
  check("published selected-body join "+f.path,!!p&&equal(norm(p.record),U.pin(f.body)));
 }
 check("two fresh leaves / six stages / full7 plus full9",equal(scope.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[7],[9]])&&scope.counts.fresh_modules===2&&scope.counts.native_stages===6&&scope.counts.explicit_arguments===16);
 check("one logical retained Foundation / no infrastructure stage",scope.dependency_closure.length===1&&scope.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums"&&scope.infrastructure.length===0);
 check("exact R95 Foundation source",equal(scope.dependency_closure[0].source,{bytes:218799,git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2",sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"}));
 check("exact retained Foundation binary authority",equal(scope.dependency_closure[0].object,{bytes:13922984,git_blob:"63f80c5d3211e3835241337b7622593246519fb3",sha256:"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"}));
 check("complete held Foundation source bytes",U.pin(input.foundation.body).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("twenty-five restored objects / thirty-five texts",Object.keys(scope.parent_context).length===60&&Object.keys(scope.parent_context).filter(p=>p.endsWith(".olean")).length===25);
 const oldScope=JSON.parse(oldFile("scope.json").body);
 check("whole original parent authority is unchanged",equal(scope.admitted_parent,oldScope.admitted_parent)&&equal(scope.parent_contract,oldScope.parent_contract)&&equal(scope.parent_context,oldScope.parent_context));
 for(const[name,raw,key]of [["root",baseline.native_parent.root,"root_admission_record"],["peer",baseline.native_parent.peer,"independent_review_record"],["acceptance",baseline.native_parent.acceptance,"acceptance_record"]])
  check("actual inherited raw "+name+" pin",equal(U.pin(raw),norm(scope.admitted_parent[key])));
 check("all three parent records bind exact60",equal(parentRoot.retained_context,scope.parent_context)&&equal(parentPeer.final60_context,scope.parent_context)&&equal(Object.fromEntries(Object.entries(parentAcceptance.final_context_records).map(([k,v])=>[k,norm(v)])),scope.parent_context));
 for(const[p,rec]of Object.entries(scope.parent_context)){
  check("retained parent original byte identity "+p,equal(norm(parentAcceptance.final_context_records[p]),rec));
 }
 check("Foundation source and object are actual members of retained60",equal(scope.parent_context["P196/Foundations/LychrelDigitSums.lean"],scope.dependency_closure[0].source)&&equal(scope.parent_context["P196/Foundations/LychrelDigitSums.olean"],scope.dependency_closure[0].object));
 check("no retained ilean or trace invented",!Object.keys(scope.parent_context).some(p=>p.endsWith(".ilean")||p.endsWith(".trace")||p.endsWith(".hash")));
 check("retained proof compilation/replay counts remain zero",scope.counts.accepted_dependency_compiles===0&&scope.counts.accepted_dependency_replays===0&&scope.accepted_prefix_native_runs===0);
 check("same exact runtime inventory",equal(scope.runtime,oldScope.runtime)&&scope.runtime.regular_file_count===4672&&scope.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 check("same official compiler and checker",scope.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&scope.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&scope.runtime.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
 const fullInterfaces=[];
 for(let i=0;i<2;i++){
  const t=scope.targets[i],h=t.full_statements[0],src=file(t.source.path).body,aud=file(t.audit.path).body;
  const name=h.endpoint.split(".").pop();
  check("exact source/audit target "+i,equal(U.pin(src),norm(t.source))&&equal(U.pin(aud),norm(t.audit)));
  check("complete exact source header "+i,count(src,h.public_header+" := by")===1&&U.args(h.public_header,name).length===[7,9][i]);
  check("complete exact imported example "+i,count(aud,h.full_header+h.header_delimiter)===1&&count(aud,h.full_call)===1);
  check("Foundation-only actual import "+i,equal([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"])&&equal(t.imports,["P196.Foundations.LychrelDigitSums"]));
  check("new target absent from all old object authorities "+i,!scope.parent_contract.modules.includes(t.module)&&!(t.context_object in scope.parent_context));
  check("literal source-specific heartbeat/implicit flags "+i,src.includes("set_option maxHeartbeats 4000000")&&src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
  check("exact fully qualified axiom endpoints "+i,equal(t.endpoints,[h.endpoint])&&equal(t.source_axiom_endpoints,[h.endpoint])&&aud.includes("#print axioms "+h.endpoint));
  check("current source uncompiled status "+i,t.source_native_acceptance===null&&t.classification==="NEW_SOURCE");
  fullInterfaces.push({module:t.module,source:U.pin(src),audit:U.pin(aud),complete_public_header:h.public_header,complete_literal_audit:aud,arguments:h.argument_names,explicit_arguments:h.explicit_arguments});
 }
 const sourcePeer=JSON.parse(evidence("spatial_source_peer").body),repair=JSON.parse(evidence("spatial_repair").body);
 check("spatial source is exact reviewed R1",scope.targets[1].source.git_blob==="07931447f45f57d19d32a7da3333c0e3693cab30"&&equal(sourcePeer.source,norm(scope.targets[1].source))&&equal(sourcePeer.audit,norm(scope.targets[1].audit))&&sourcePeer.passed===187&&sourcePeer.failed===0&&sourcePeer.findings_count===22);
 check("complete R1 source review kept as existing authority",U.pin(evidence("spatial_source_peer").body).git_blob==="2af8836bbe641e161e1507c4efbe10f49eea1618"&&sourcePeer.status==="PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
 check("original failed source and unknown cause retained",contract.spatial_history.old_failed_source==="8365a45421f3f4a6541142c290f9c481a202d458"&&contract.spatial_history.prior_failure_cause==="UNKNOWN"&&contract.spatial_history.old_charge_reset===false&&repair.original_failed_source==="8365a45421f3f4a6541142c290f9c481a202d458");
 function pyBlocks(raw){
  const out={},lines=raw.split("\n");let cls="";
  for(let i=0;i<lines.length;i++){
   const cm=lines[i].match(/^class (\w+)/);if(cm)cls=cm[1];
   const fm=lines[i].match(/^(    )?def (\w+)\(/);if(!fm)continue;
   const indent=fm[1]?4:0,key=(indent?cls+".":"")+fm[2];let end=i+1;
   for(;end<lines.length;end++){if(!lines[end].trim())continue;const spaces=lines[end].match(/^ */)[0].length;if(spaces<=indent)break;}
   out[key]=lines.slice(i,end).join("\n").trimEnd()+"\n";
  }
  return out;
 }
 const before=pyBlocks(oldController),after=pyBlocks(controller),gb=pyBlocks(engine);
 const changed=Object.keys(before).filter(k=>after[k]&&after[k]!==before[k]),added=Object.keys(after).filter(k=>!before[k]),removed=Object.keys(before).filter(k=>!after[k]);
 check("only five existing controller functions change",equal(changed,["load_spec","FreshTwo.__init__","FreshTwo.prepare","FreshTwo.run","FreshTwo.close_receipt"]),changed);
 check("only budget and auxiliary wrappers are new",equal(added,["FreshTwo.remaining","FreshTwo.auxiliary_unchanged","FreshTwo.process"])&&removed.length===0,added);
 for(const name of Object.keys(before).filter(k=>before[k]===after[k])){
  check("whole unchanged inherited function "+name,after[name]===before[name]);
  spans.push({name,record:U.pin(after[name]),classification:"WHOLE_LITERAL_UNCHANGED"});
 }
 for(const name of [...changed,...added])spans.push({name,record:U.pin(after[name]),classification:added.includes(name)?"NEW_BOUNDED_WRAPPER":"EXACT_POSITIONED_DELTA"});
 for(const path of ["helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"])
  check("whole established helper unchanged "+path,file(path).body===oldFile(path).body);
 check("whole compact authentication/hydration class unchanged",controller.slice(controller.indexOf("class CompactInput:"),controller.indexOf("class FreshTwo("))===oldController.slice(oldController.indexOf("class CompactInput:"),oldController.indexOf("class FreshTwo(")));
 check("all thirteen complete before/after pairs retained",inverse.pairs.length===13&&inverse.counts.stages===48&&inverse.counts.positions===48);
 let positions=0;
 for(const p of inverse.pairs){
  check("inverse original/selected digests "+p.path,equal(U.pin(p.before),norm(p.before_record))&&equal(U.pin(p.after),norm(p.after_record))&&p.after===file(p.path).body);
  if(p.kind==="DERIVED_FROM_REVIEWED_COMPONENT")check("authentic complete reviewed baseline "+p.path,p.before===oldFile(p.path).body);
  let s=p.before;let good=true;
  for(const z of p.stages){positions++;good=good&&Number.isInteger(z.position)&&z.position>=0&&s.slice(z.position,z.position+z.before.length)===z.before;s=s.slice(0,z.position)+z.after+s.slice(z.position+z.before.length);}
  check("complete positioned forward "+p.path,good&&s===p.after);
  for(const z of p.stages.slice().reverse()){good=good&&s.slice(z.position,z.position+z.after.length)===z.after;s=s.slice(0,z.position)+z.before+s.slice(z.position+z.after.length);}
  check("complete positioned inverse "+p.path,good&&s===p.before);
 }
 check("exactly forty-eight edit positions executed",positions===48);
 const rem=after["FreshTwo.remaining"],run=after["FreshTwo.run"],aux=after["FreshTwo.auxiliary_unchanged"],proc=after["FreshTwo.process"],prep=after["FreshTwo.prepare"],close=after["FreshTwo.close_receipt"];
 check("whole inherited aggregate limits unchanged",equal(scope.limits,oldScope.limits)&&scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800);
 check("all owner and outer resource ceilings literal",scope.targets.every(t=>equal(t.stage_limits,{wall_seconds:1200,cpu_seconds:1200})&&equal(t.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3})));
 includes("module remainder subtracts monotone wall and actual child CPU",rem,["wall, cpu = super().remaining()",'module["native_wall_seconds"] - (time.monotonic() - self.module_started)',"g.resource.getrusage(g.resource.RUSAGE_CHILDREN)",'module["native_cpu_seconds"] - used_cpu',"require(module_wall > 0","require(module_cpu >= 1","wall, cpu = min(wall, module_wall), min(cpu, module_cpu)",'wall = min(wall, active["wall_seconds"])','cpu = min(cpu, active["cpu_seconds"])']);
 check("one charge interval starts outside stage loop",count(run,"self.module_started = time.monotonic()")===1&&count(run,"self.module_cpu_start = g.resource.getrusage")===1&&run.indexOf("self.module_cpu_start =")<run.indexOf('for kind in ("compile", "replay", "audit")'));
 check("interstage checks and exports remain charged",run.indexOf('self.export("stage", name)')<run.indexOf("self.active_module_limits = None")&&run.includes("wall_elapsed_including_stage_evidence_seconds")&&run.includes("measured_child_cpu_seconds"));
 check("module budget checked before accepted module",run.indexOf("self.remaining()",run.indexOf('for kind in ("compile"'))<run.indexOf('self.accepted[row["module"]] ='));
 includes("source/replay/audit uses actual process caps",gb["StandaloneGate.process"],["wall, cpu = self.remaining()","timeout = min(wall, stage_limit)","preexec_fn=lambda: self.child_limits(cpu, inherited_mask)","start_new_session=True","Cleanup is unconditional even if the process leader has already exited.","kill_group()"]);
 includes("actual OS limits remain strict",gb["StandaloneGate.child_limits"],["resource.RLIMIT_AS","resource.RLIMIT_CPU","resource.RLIMIT_CORE","resource.RLIMIT_FSIZE","os.sched_setaffinity(0, {self.cpu})","# RLIMIT_STACK remains the inherited default."]);
 check("warningAsError and one thread exact",engine.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]')&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.default_stack_unchanged===true);
 check("audit and cleanup retain stricter inherited limits",scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3&&gb["StandaloneGate.stage"].includes('cap = self.limits["per_audit_wall_seconds"]'));
 function budget(globalWall,globalCPU,elapsed,cpuUsed,stageLimit){
  if(globalWall<=0||globalCPU<1)throw Error("aggregate");
  const mw=1190-elapsed,mc=1190-cpuUsed;
  if(mw<=0)throw Error("module_wall");if(mc<1)throw Error("module_cpu");
  return{wall:Math.min(globalWall,mw,1200,stageLimit),cpu:Math.min(globalCPU,mc,1200)};
 }
 const budgetCases=[
  {name:"initial module",args:[1800,1800,0,0,1800],expected:{wall:1190,cpu:1190}},
  {name:"compile/replay charge retained",args:[1300,1700,500,100,1800],expected:{wall:690,cpu:1090}},
  {name:"audit is at most60",args:[1300,1700,500,100,60],expected:{wall:60,cpu:1090}},
  {name:"aggregate dominates",args:[10,5,500,100,60],expected:{wall:10,cpu:5}},
  {name:"expired module wall",args:[1800,1800,1190,0,1800],reject:"module_wall"},
  {name:"fractional CPU remainder under1 rejects",args:[1800,1800,100,1189.5,1800],reject:"module_cpu"},
  {name:"expired aggregate rejects",args:[0,1800,0,0,60],reject:"aggregate"}
 ];
 for(const x of budgetCases){let value=null,error=null;try{value=budget(...x.args);}catch(e){error=e.message;}const pass=x.reject?error===x.reject:equal(value,x.expected)&&error===null;fixtures.push({kind:"JAVA_SCRIPT_MODEL_NOT_PYTHON",name:x.name,args:x.args,value,error,pass});check("independent resource model "+x.name,pass);}
 check("only N4 has an auxiliary output",scope.targets[0].auxiliary_ilean?.required_after_compile===true&&scope.targets[1].auxiliary_ilean===null);
 includes("auxiliary compiler invocation guarded before mutation",proc,['row = self.active_ilean_target','return super().process(name, command, stage_limit)','require(name.endswith("-compile") and command == expected','and not path.exists() and not path.is_symlink()','command[-1:-1] = ["-i", str(path)]']);
 check("actual command receipt sees inserted -i",proc.indexOf('command[-1:-1] = ["-i", str(path)]')<proc.indexOf("result = super().process")&&gb["StandaloneGate.process"].includes('"name": name, "command": command')&&gb["StandaloneGate.stage"].includes('"command": command, "process": process_receipt'));
 includes("actual ilean nonempty, capped and readonly",proc,['record = g.file_record(path, policy["maximum_bytes"])','require(record["bytes"] > 0','path.chmod(0o444)','"partial_record_error": partial_error','self.export("required", "n4-ilean-original.json")']);
 check("all later stages and final acceptance retain exact auxiliary fingerprint",count(run,"self.auxiliary_unchanged()")===3&&aux.includes('require(actual == saved["record"]')&&aux.includes("exact_paths(directory) == expected"));
 check("compiler-created output does not enter strict66",scope.targets[0].auxiliary_ilean.part_of_strict_context===false&&scope.targets[0].auxiliary_ilean.maximum_bytes===536870912&&run.includes('"auxiliary_outputs_in_strict_context": False')&&run.includes("len(final) == 66"));
 check("strict side-output policy does not fabricate Foundation support",contract.ilean.Foundation_ilean_created===false&&contract.parent_authority.Foundation_ilean_record===null&&run.includes('"Foundation_ilean_created": False'));
 check("official Lean CLI source supports -i",evidence("official_lean_cli_v4_19_0").body.includes("case 'i':\n                ilean_fn = optarg;")&&U.pin(evidence("official_lean_cli_v4_19_0").body).git_blob==="ba106b5349e17f088c70394170a03d230685b459");
 const expectedCommand=["/exact/lean","-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root=/owned/context","-o",scope.targets[0].context_object,scope.targets[0].context_source];
 const commandCases=[
  {name:"exact N4 compile",stage:"01-compile",command:expectedCommand,pass:true},
  {name:"replay cannot obtain -i",stage:"02-replay",command:expectedCommand,pass:false},
  {name:"source replacement rejects",stage:"01-compile",command:[...expectedCommand.slice(0,-1),scope.targets[1].context_source],pass:false},
  {name:"missing warning guard rejects",stage:"01-compile",command:expectedCommand.filter(x=>x!=="-DwarningAsError=true"),pass:false},
  {name:"existing injected -i rejects",stage:"01-compile",command:[...expectedCommand,"-i","unowned"],pass:false}
 ];
 for(const x of commandCases){const observed=x.stage.endsWith("-compile")&&equal(x.command,expectedCommand);const pass=observed===x.pass;fixtures.push({kind:"JAVA_SCRIPT_COMMAND_GUARD_MODEL_NOT_PYTHON",name:x.name,accepted:observed,expected:x.pass,pass});check("independent command guard model "+x.name,pass);}
 check("runtime old dependencies only copied",prep.includes('for relative, expected in s["parent_context"].items():')&&prep.includes("self.install(relative, raw)")&&!prep.includes("self.stage("));
 check("only selected fresh leaves enter native loop",count(run,'self.stage(number, kind, row, "NEW_SOURCE")')===1&&run.includes('for row in self.scope["targets"]:')&&!run.includes('self.scope["parent_contract"]["modules"]'));
 includes("same actual object replay and full audit unchanged",gb["StandaloneGate.stage"],['require(module not in self.objects','command = [str(self.checker), "-v", module]','require(after == before, "Official replay changed its object or imports")','require(after == before, "Imported audit changed objects or source bytes")']);
 includes("whole strict context rejects unexpected files or synthetic traces",gb["StandaloneGate.context_snapshot"],['require(actual == expected','require(records[name] == old','require(records[module.replace(".", "/") + ".olean"] == old','x.endswith(".trace") or x.endswith(".hash")']);
 check("standard axiom whitelist exact",equal(scope.allowed_axioms,["Classical.choice","Quot.sound","propext"])&&engine.includes('require(set(values) == set(expected), "Incomplete or unexpected printed axioms")')&&engine.includes('require(all(set(x) <= set(allowed) for x in values.values()), "Disallowed axiom")'));
 check("compile and complete imported type axiom observations compared",run.includes('require(observations["compile"] == observations["audit"]'));
 check("acceptance requires every selected original stage",run.includes('len(self.stage_records) == 6 and all(r["status"] == "PASS" for r in self.stage_records)')&&run.includes("all(self.objects[m] == old for m, old in self.parent_objects.items())"));
 check("partial object does not confer acceptance",close.includes('"partial_object_presence_is_not_acceptance": True')&&close.includes('"accepted_fresh_modules": self.accepted')&&close.includes('"module_budget_observations": self.module_budget_observations'));
 check("current null binding fails production state gate",binding.state!=="ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_TWO_FRESH"&&after.check_binding.includes('binding["state"] == "ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_TWO_FRESH"'));
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])check("actual activation remains NULL "+k,binding[k]===null);
 check("immutable source and controller bound before materialization",after.main.indexOf("check_binding(binding, spec)")<after.main.indexOf("prepared = CompactInput")&&after.check_binding.includes('os.environ.get("GITHUB_SHA") == binding["source_commit"]')&&after.check_binding.includes('valid_pin(binding["scope_record"], "scope") == SPEC'));
 check("actual parent archive admission and complete raw authorities mandatory",controller.includes('g.require_identity(primary_record, b["primary_binding_record"]')&&controller.includes('root_review["retained_context"] == s["parent_context"]')&&controller.includes('peer_review["final60_context"] == s["parent_context"]'));
 check("whole ZIP inventory/member identities checked",controller.includes('set(members) == set(rows) | {selection_name}')&&controller.includes('self.copy_member(archive, members[prefix + relative], relative, expected)')&&controller.includes('g.require_identity(self.archive_record, b["archive_record"]'));
 check("safe zip path and CRC-covered reads unchanged",controller.includes("info.orig_filename == info.filename and not info.flag_bits & 1")&&controller.includes("with archive.open(info, \"r\") as source")&&controller.includes("os.O_EXCL | os.O_NOFOLLOW")&&controller.includes('require(exact_paths(self.root) == set(self.records)'));
 check("component has no network/provider/ref/workflow action",!/\burlopen\b|\brequests\.(get|post)\b|api\.github\.com\/repos/.test(controller)&&!input.files.some(f=>f.path.endsWith(".yml")||f.path.endsWith(".yaml"))&&binding.provider_requests_by_component===0);
 check("future host must preserve existing nested compact instead of reacquiring",contract.carrier_plan.required_unchanged_nested_path==="original/compact320.zip"&&contract.carrier_plan.old_provider_endpoint_reacquisition===false&&contract.carrier_plan.current_full32_full31_host_unchanged===true);
 check("owner source/control and execution gates explicitly pending",contract.pending.owner_control_reviews===true&&contract.pending.current_carrier_binding===true&&contract.pending.current_execution_binding===true&&contract.pending.activation===true&&contract.pending.hosted_syntax_import_preflight===true);
 check("whole original artifact remains essential",contract.ilean.whole_file_retained_in_child_evidence===true&&contract.ilean.binary_console_export===false&&exporter.includes('"full_raw_originals_remain_in_artifact": True'));
 const author=eval("("+records.verifier+")")(input),authorRaw=JSON.stringify(author,null,2)+"\n";
 check("whole current author375 report actually reproduced",authorRaw===records.checks&&author.passed===375&&author.failed===0,U.pin(authorRaw));
 const findings=[
  "The reviewed component is inactive: new2/full7+full9/six stages; logical retained dependency is exact R95 Foundation. All25 objects/full60 files form the authenticated restoration context, not25 new proofs.",
  "Both exact current source/audit pairs and complete public interfaces are preserved. The spatial R1 reuses the genuine187+22 source review; no source mathematics is re-proved here.",
  "The exact parent acceptance, Root admission and independent original review all bind the same complete60 context. Foundation source8a865 and original object63f80 are exact members; no by-name provider substitution occurs.",
  "The established engine, raw exporter and runtime extractor remain whole-byte identical. Twenty controller functions are unchanged; five existing functions have reversible changes and three bounded wrappers are added.",
  "All thirteen complete before/after records and forty-eight positioned forward/inverse edits reproduce exactly, retaining the original baseline and intermediate author history.",
  "Resource controls are cumulative1190 wall/measured-child-CPU per module, with no reset between compile/replay/audit. Outer stage1200, aggregate1800, audit60, cleanup3, 8GiB, one CPU/thread and inherited default stack remain explicit.",
  "Independent JavaScript arithmetic fixtures validate the resource minima, rejection at exhausted budgets and interstage charging. These fixtures are not actual Python or native execution.",
  "N4 receives -i only after exact current compile-command equality; the mutable command is updated before the inherited process and stage receipts. Replay/audit/other source commands cannot obtain that side output.",
  "The real N4 ilean must be nonempty, within inherited RLIMIT_FSIZE, readonly after compile and fully fingerprinted through every later stage and final acceptance. Partial failures preserve the actual receipt. No Foundation ilean is created.",
  "The auxiliary file is separately retained evidence, outside strict context66 and without mathematical credit. Its whole bytes require final artifact custody; console exports intentionally carry its receipt rather than its binary.",
  "The official checker replays the same created object; full imported audits preserve every intended argument and compare source/audit axiom observations. Missing endpoints, changed objects, unexpected context files and disallowed axioms reject.",
  "The component restores the exact4672-file runtime and genuine compact selection with complete member identities, safe path/type checks and streamed ZIP CRC validation. It contains no provider endpoint acquisition.",
  "Null execution and carrier fields cannot pass check_binding. A concrete Root/179 host must supply and validate actual source/run/job/custody/review fields, preserving original/compact320.zip without reacquiring its old provider endpoint.",
  "Current owner control reviews, hosted Python syntax/import preflight, host/workflow review and activation remain separate requirements. This source-control verdict is not native success or a whole-host activation verdict.",
  "The original failed classifier source and empty-log minus9 outcome remain historical; its cause is not inferred and no prior charge is reset.",
  "All native/provider-original/ref counts for this reviewer are zero. Current author375 was actually replayed; older source and parent reports are exact bound authorities, not silently re-executed."
 ];
 const failed=checks.filter(x=>!x.pass);
 return{
  schema:"p196-root334-independent-reserved-n4-spatial-control-review-v1",
  status:failed.length?"FAIL_COMPONENT_SOURCE_CONTROL":"PASS_COMPONENT_SOURCE_CONTROL_ACTIVATION_UNBOUND",
  reviewer:"verification_route",reviewed_index:expected.index,
  source_control_correction_required:failed.length!==0,
  independent_checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,checks,
  findings_count:findings.length,findings,
  current_author_reproduction:{checks:375,whole_bytes_exact:authorRaw===records.checks,record:U.pin(authorRaw)},
  selected:{controller:expected.controller,scope:expected.scope,inactive_binding:expected.binding,complete_inverse:expected.inverse},
  full_interfaces:fullInterfaces,
  scope:{new_modules:2,full_endpoints:2,explicit_arguments:[7,9],native_stages:6,logical_old_modules:1,logical_closure:3,restored_old_objects:25,restored_context_files:60,initial_context_files:64,final_objects:27,final_context_files:66,auxiliary_ilean_files:1,old_native:0},
  actual_source_span_table:spans,independent_data_model_fixtures:fixtures,
  parent_authority:scope.admitted_parent,retained_context:scope.parent_context,runtime:scope.runtime,
  resource_policy:{aggregate:scope.limits,per_target:scope.targets.map(t=>({module:t.module,stage:t.stage_limits,module_interval:t.module_limits}))},
  execution:{cloud_javascript:true,python:false,python_AST:false,host:false,Lean:false,native:0,provider_originals:0,ref_mutations:0,workflow_dispatches:0},
  pending:["Other owner control clearance","Exact current carrier/runtime restoration","Concrete host/workflow and bound execution identities","Actual Python syntax/import preflight","Sole authorized native attempt and complete original evidence","Separate final mathematical admission"]
 };
}
)(input.component);
 const host=(function reviewReservedN4SpatialHost(records, componentRecords) {
 const U=eval("(function(){const sha256=function sha256Text(s) {\n const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}\n const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);\n const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\n const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));\n for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}\n let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}\n return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}\n  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");}\n  function pin(s){const p=sha256(s);return {...p,git_blob:sha1(\"blob \"+p.bytes+\"\\0\"+s)};}\n  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}\n  function compact(s){return s.replace(/\\s+/g,\"\");}\n  function occurrences(s,t){return s.split(t).length-1;}\n  function replaceOne(scope,s,a,b){check(scope,\"unique patch origin \"+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}\n  function declarations(s) {\n    const matches=[...s.matchAll(/^(private\\s+)?(theorem|def)\\s+([A-Za-z0-9_'.]+)/gm)], out={};\n    for(let n=0;n<matches.length;n++){\n      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;\n      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;\n      const text=s.slice(start,end).trimEnd()+\"\\n\";let depth=0,eq=-1;\n      for(let i=m[0].length;i<text.length;i++){const c=text[i];if(\"([{\".includes(c))depth++;else if(\")]}\".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===\":=\"&&(m[2]===\"def\"||/^:=\\s*by\\b/.test(text.slice(i)))){eq=i;break;}}\n      if(eq<0)throw Error(\"No top-level assignment \"+m[3]);\n      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};\n    }return out;\n  }\n  function args(header,name){\n    let p=header.indexOf(name)+name.length,a=[];\n    while(p<header.length){while(/\\s/.test(header[p]||\"\"))p++;if(!\"({[\".includes(header[p]||\"\\0\"))break;const st=p,open=header[p],close={\"(\":\")\",\"{\":\"}\",\"[\":\"]\"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(\":\");if(colon<0)throw Error(\"Missing typed binder\");a.push(...inner.slice(0,colon).trim().split(/\\s+/));}\n    return a;\n  }\nreturn {declarations,pin,args};})()");
 const expected={"packet":{"bytes":16253,"sha256":"8f057080fc72bef510bcc1d2879cb89e4bd5f2a5b9a3b7c1a327ab79cc7e3d5d","git_blob":"3bab3ef3e7118262e6146be9f7da92e3d6763a9e"},"controller":{"bytes":42180,"sha256":"9b4203108e0e16734b738d67e867559ef87d4ceae2aa2ecead9573856865dbe6","git_blob":"c6eccdd8decc1b2a3e8d41ef61f04f34bd20a0f2"},"spec":{"bytes":21768,"sha256":"5943c3a106549c14d9075ea17e496f381b1f83359d1326eab891ba8e048b8302","git_blob":"7ad6364b0d2eaea098adf7eaaa6342049f3269a1"},"workflow":{"bytes":3006,"sha256":"2599cefef121748bbec683a9e6a031789f57e54ec2b5a72e85d16ef8a5466427","git_blob":"1aafd5006beb6dd69d8cb3678bb8a41cb7dc910d"},"binding":{"bytes":836,"sha256":"653aec6f593bfdae3c62e4ad129cf7da6d852cf69a6a87c2ec0992673b836ea9","git_blob":"26000b20b4f7cd51563f0ba388680c186e8af775"},"peer":{"bytes":10466,"sha256":"7dc50bfd9dd135c1660c56ce717ea662f066023f5acbba749f95c064d80d4257","git_blob":"637d7f3b3f3484b01e7839e13aaca400a58cda8a"},"peer_index":{"bytes":4570,"sha256":"5421afc89d5ff9bf6bb9f598d9d2c973173b907a502ca5304a21c48d1dc23678","git_blob":"27700a221212731c9f98ded499043ef7f450dbc7"},"readiness":{"bytes":3907,"sha256":"877f64a88e8de8d3f08674e857e9f3adda2e88c1210a529ca70398194769aeb0","git_blob":"ff22538e32491e75de298e241d3bfbc8e8a47dda"},"peer_verifier":{"bytes":20670,"sha256":"69f28089a836442186aa0ebabb583f957fdcf8ed459a0046831b8da483217fae","git_blob":"5c4a3671ea53a9ee461d6313a4a565feab943737"},"peer_input":{"bytes":1383756,"sha256":"4e49091ed40b0d94f3d347a8db30cfef6fec878c7a66fd147ec6aaebd9cd0481","git_blob":"e1857a685c422c69b123d83d01ba86813c2e5c14"},"peer_checks":{"bytes":12563,"sha256":"cda4b8f96d276c74a8498d9da203cbf24fcb8dab81bb4442d2012431bad4a7ed","git_blob":"38858d80432629366905df38bdc3ad44800072a3"}};
 const checks=[],fixtures=[];
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.computed_git_blob});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b);
 function check(name,pass,evidence){const row={name,pass:pass===true};if(evidence!==undefined)row.evidence=evidence;checks.push(row);}
 function has(name,raw,parts){check(name,parts.every(p=>raw.includes(p)),parts);}
 for(const [name,p] of Object.entries(expected)){
  if(typeof records[name]!=="string")throw Error("Missing exact host input: "+name);
  check("Whole immutable input "+name,eq(U.pin(records[name]),p),p);
 }
 const packet=JSON.parse(records.packet),spec=JSON.parse(records.spec),activation=JSON.parse(records.binding),peer=JSON.parse(records.peer),peerIndex=JSON.parse(records.peer_index),readiness=JSON.parse(records.readiness);
 const scope=JSON.parse(componentRecords.scope),componentInput=JSON.parse(componentRecords.inputs);
 const host=records.controller,wf=records.workflow,driver=componentRecords.controller;
 const pincheck=(name,raw,p)=>check(name,eq(U.pin(raw),norm(p)),norm(p));
 for(const [key,name] of [["controller","controller"],["spec","spec"],["workflow","workflow"],["inactive_activation","binding"]])pincheck("Author host selection "+key,records[name],packet.host[key]);
 for(const [key,name] of [["controller","controller"],["spec","scope"],["binding_template","binding"]]){
  pincheck("Host literal component "+key,componentRecords[name],spec.component[key]);
  pincheck("Peer literal component "+key,componentRecords[name],peer.selected[key==="binding_template"?"component_template":key==="spec"?"component_scope":"component_controller"]);
 }
 check("Same component index in every authority",spec.component.index===U.pin(componentRecords.index).git_blob&&packet.unchanged_component.index===spec.component.index&&peer.selected.component_index===spec.component.index);
 check("Current host index bound by peer and Root readiness",peer.author_index===expected.packet.git_blob&&readiness.host_author_index===expected.packet.git_blob);
 check("Peer reports source-only status and no correction",peer.status==="PASS_SOURCE_ONLY_NO_REMAINING_HOST_CORRECTION"&&peer.remaining_blockers.length===0&&peer.operations.source_corrections===0);
 check("Readiness retains owner receipt gate",readiness.status==="PASS_SOURCE_READY_OWNER_CONTROL_RECEIPTS_REQUIRED"&&eq(readiness.owner_receipts_required,["82_successor358","295","356"]));
 const ciFiles=new Map(componentInput.files.map(x=>[spec.component.directory+"/"+x.path,x]));
 for(const row of spec.source_files){
   const f=ciFiles.get(row.path);
   if(f)pincheck("Whole component source retained "+row.path,f.body,row);
 }
 check("Exactly ten current component texts and one transport helper",spec.source_files.length===11&&spec.source_files.filter(x=>ciFiles.has(x.path)).length===10);
 check("Whole native resource object unchanged",eq(spec.native_limits,scope.limits));
 check("Whole input preparation limits unchanged",eq(spec.preparation_limits,scope.preparation_limits));
 check("Two targets retain 1190 cumulative wall and CPU",scope.targets.length===2&&scope.targets.every(x=>eq(x.module_limits,spec.component.per_module_limits))&&spec.component.per_module_limits.native_wall_seconds===1190&&spec.component.per_module_limits.native_cpu_seconds===1190&&spec.component.per_module_limits.cleanup_wall_seconds===3);
 check("Stage1200 and three-second cleanup",eq(spec.component.per_stage_limits,{wall_seconds:1200,cpu_seconds:1200})&&scope.targets.every(x=>eq(x.stage_limits,spec.component.per_stage_limits)));
 check("Same aggregate1800 and audit60 with eightGiB one thread",spec.native_limits.overall_wall_seconds===1800&&spec.native_limits.overall_cpu_seconds===1800&&spec.native_limits.per_audit_wall_seconds===60&&spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.threads===1&&spec.native_limits.one_cpu===true);
 check("Exact full7/full9 six-stage context",eq(spec.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:16,native_stages:6})&&spec.counts.parent_objects===25&&spec.counts.parent_context_files===60&&spec.counts.final_objects===27&&spec.counts.final_context_files===66);
 check("No accepted source/kernel/audit replay",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"].every(k=>spec.counts[k]===0));
 check("Exact323 sole carrier descriptor",eq(spec.parent.artifact,{id:17953300472,bytes:1305798291,sha256:"f7485a1328bc9607183d47e614e1eab7ea94b0a7de0fd6d51ff271f972f1888c"}));
 check("Current323 parent source/run/job bound",spec.parent.source_commit==="ae10913c3ba6034d36c095045057ff53528ffadc"&&spec.parent.run_id===52051810530&&spec.parent.job_id===160944391370&&spec.parent.attempt===1);
 check("Complete323 binding and exact462 members",spec.parent.binding.computed_git_blob==="4005d12e8fcbd6e480f04f4ceed8c62da5c5c714"&&spec.parent.binding.bytes===121841&&spec.parent.payload_files===461&&spec.parent.regular_files===462);
 check("320 only retained historical member",spec.parent.retained_compact_member==="original/compact320.zip"&&spec.paths.compact_archive==="retained/compact320.zip"&&spec.compact_parent.artifact.id===17951617177&&spec.compact_parent.artifact.bytes===622486777);
 check("Historical route forbidden and new route singular",spec.forbidden_artifact_ids.includes(17951617177)&&!spec.forbidden_artifact_ids.includes(17953300472)&&spec.counts.current323_archive_endpoint_requests===1&&spec.counts.current323_storage_transfers===1&&spec.counts.historical_archive_requests===0&&spec.historical_compact_provider_requests===0);
 check("Single historical materialization no recursion",spec.explicit_local_historical_archive_materializations===1&&spec.recursive_history_copies===0&&spec.whole_current323_retained===true);
 check("No invented archive-only selection identity",spec.compact_parent.selection_record===null&&spec.compact_parent.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP");
 check("N4 auxiliary output remains outside strict66",spec.component.N4_auxiliary_ilean.part_of_strict_context===false&&spec.component.N4_auxiliary_ilean.path==="child/evidence/auxiliary-products/ZeroGapOneSixHighThirdFourthBound.ilean"&&spec.component.N4_auxiliary_ilean.receipt==="child/evidence/n4-ilean-original.json");
 check("Inactive activation has no guessed owner or future source",activation.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance","owner_review_82","owner_review_295","owner_review_356"].every(k=>activation[k]===null));
 check("Activation selects exact host/workflow/spec",activation.controller_git_blob===expected.controller.git_blob&&activation.spec_git_blob===expected.spec.git_blob&&activation.workflow_git_blob===expected.workflow.git_blob&&activation.parent_artifact_id===17953300472);
 has("Source gate enforces actual activation and owner receipt fields",host,['activation["state"] == "ROOT_BOUND_ONE_CURRENT323_FOR_N4_SPATIAL"','"owner_review_82", "owner_review_295", "owner_review_356"','re.fullmatch("[0-9a-f]{40}", activation[field])','"Current base, source review, or sole carrier clearance is not bound"']);
 has("Whole exact clean source and two-path activation guard",host,['== [source["source_commit"], activation["base_commit"]]','changed == {w["active_path"]: "A", w["activation_path"]: "M"}','["status", "--porcelain=v1", "--untracked-files=all"]','active == inactive and active_record == inactive_record','identity(h.git(workspace, ["show", activation["base_commit"] + ":" + path])) == rec']);
 has("Exact native limits required before any intake",host,['component_spec["limits"] == spec["native_limits"]','component_spec["preparation_limits"] == spec["preparation_limits"]','component_spec["counts"]["native_stages"] == 6','component_spec["counts"]["explicit_arguments"] == 16']);
 has("Actual preflight parses current Python without executing native",host,['ast.parse(own_raw.decode("utf-8")','ast.parse(body.decode("utf-8")','if args == ["preflight"]:','"provider_requests": 0','source_preflight(spec, raw)']);
 has("Whole323 all-member guards precede local compact binding",host,['self.current323_authenticated and self.compact_record is not None','set(members) == set(binding["files"]) | {p["binding"]["member"]}','len(records) == p["regular_files"]','expected_record(self.compact_record, records[p["retained_compact_member"]]']);
 has("Current original binding rejects diagnostic/partial custody",host,['binding["custody_errors"] == []','binding["unverified_diagnostic_files"] == {}','binding["whole_compact_verified"] is True','binding["request_counts"] == counts','binding["fallback_upload_paths"] == []']);
 has("Every current323 original byte is checked without installing its new objects",host,['for member, info in sorted(members.items(), key=lambda item: item[1].header_offset):','records[member] = self.stream_member(archive, info, expected, destination)','destination = None','"current323_native_outputs_installed": 0','"new_component_dependency_scope": "EXACT_ORIGINAL317_PARENT25"']);
 has("Nested320 descriptor cannot be relabelled323",host,['expected["bytes"] == compact["artifact"]["bytes"]','expected["sha256"] == compact["artifact"]["sha256"]','compact.update(','artifact_id=parent["artifact"]["id"]','whole_compact_carrier_custody=str(self.out / self.spec["paths"]["compact_archive"])']);
 has("Original source/job completion join remains exact",host,['source["source_records"] == p["reviewed_source_records"]','job["id"] == p["job_id"] and job["run_id"] == p["run_id"]','job["head_sha"] == p["source_commit"]','result["status"] == p["original_host_success_status"]','result["failure"] is None and result["native_failure"] is None','result["accepted_prefix_replays"] == 0']);
 has("New job key passed to unchanged component GITHUB_JOB guard",host,['workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"]','self.component.check_binding(binding, self.scope)']);
 has("Actual runtime restored only from authenticated exact compact",host,['prepared = self.component.CompactInput(self.scope, binding)','prepared.authenticate().materialize_runtime()','prepared.root == self.tmp / self.spec["paths"]["materialized_input_directory"]','prepared.runtime == self.tmp / self.spec["paths"]["runtime_directory"]','prepared.archive == self.out / self.spec["paths"]["compact_archive"]']);
 has("Current source immutable before and throughout native loop",host,['"pre-native source " + relative','gate.protected_inputs[str(path)] = protected','gate.protected_inputs[str(binding_path)]','gate = self.component.FreshTwo(self.scope, self.scope_raw, binding, bound_raw, prepared)']);
 has("Whole original stage receipt is always closed without masking native failure",host,['gate.run()','finally:\n                try:\n                    gate.close_receipt(failure)','failure is None and not gate.export_errors','"Fresh two-module gate failed; exact original stage streams remain retained"']);
 has("Host only invokes one current acquisition before exact component",host,['self.current_job(token)\n        path = self.acquire(token)\n        self.authenticate_current323(path)\n        self.execute_component()']);
 has("Host source explicitly preserves failed stages without claiming acceptance",host,['"FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"','"native_failure": self.native_failure','"accepted_prefix_recompilations": 0, "accepted_prefix_replays": 0','"provider_requests_by_component": 0']);
 has("Collector single use, counters before full hashing, bounded inventory",host,['"Collection is single-use"','"Unbounded current request events"','time.monotonic() - started < spec["limits"]["collection_wall_seconds"]','spec["limits"]["collection_file_limit"]','spec["limits"]["collection_total_bytes"]']);
 has("Complete or partial artifacts survive in owned or fallback upload paths",host,['os.rename(path, target)','fallback.append(str(path))','"UNVERIFIED_DIAGNOSTIC_BYTES"','"retained_in_output": True','"native_acceptance_claimed_by_collector": False']);
 has("Auxiliary file and raw receipt have explicit original-inventory slots",host,['"observed_N4_ilean": files.get(spec["component"]["N4_auxiliary_ilean"]["path"])','"observed_N4_ilean_receipt": files.get(spec["component"]["N4_auxiliary_ilean"]["receipt"])','"exact_runtime_zip_retained": files.get("input/runtime-cache/exact-r95.zip")']);
 has("Workflow is bounded read-only branch activation",wf,['name: Compile N4 and spatial R1 in retained compact R95','contents: read','actions: read','cancel-in-progress: false','timeout-minutes: 60','fetch-depth: 2','persist-credentials: false']);
 has("Workflow pins both exact host authorities before intake",wf,[expected.controller.git_blob,expected.spec.git_blob,'n4_spatial_host.py preflight','n4_spatial_host.py run']);
 has("Workflow one-thread and memory controls match native policy",wf,['LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','ulimit -v 8388608']);
 has("Workflow always collects and uploads whole child evidence",wf,['if: always()','n4_spatial_host.py collect','include-hidden-files: true','compression-level: 0','if-no-files-found: error','p196-original18-standalone','p196-fresh2-compact25-input']);
 check("Two always workflow steps, no broad old replay command",(wf.match(/if: always\(\)/g)||[]).length===2&&!wf.includes("workflow_dispatch:")&&!wf.includes("gh workflow"));
 const pinInput=JSON.parse(records.peer_input);
 const pU=Function(pinInput.utility_source+";return P196RawDataBytes;")();
 const peerResult=Function(records.peer_verifier+";return verifyRetained323N4SpatialHostIndependent;")()(pinInput,pU);
 const peerRaw=JSON.stringify(peerResult,null,2)+"\n";
 check("Existing independent84 whole report reproduced exactly",peerRaw===records.peer_checks&&peerResult.check_count===84&&peerResult.failed_count===0,U.pin(peerRaw));
 const author=JSON.parse(pinInput.author_input.raw);
 check("Author input raw identity remains whole",eq(U.pin(pinInput.author_input.raw),norm(pinInput.author_input.identity)));
 check("Peer author103 reproduction remains bound",peer.author_reproduction.check_count===103&&peer.author_reproduction.status==="EXACT_REPRODUCTION"&&pinInput.author_reproduction.check_count===103);
 check("Peer inverse contains all15 pairs and all47 stages66 positions",peer.inverse.whole_pairs===15&&peer.inverse.literal_copies===11&&peer.inverse.changed_files===4&&peer.inverse.stages===47&&peer.inverse.positions===66&&peer.inverse.both_directions_exact===true);
 check("All prior original counters remain separate in peer report",peer.operations.native_processes===0&&peer.operations.provider_requests===0&&peer.pending_runtime_and_owner_conditions.new_native_acceptance==="NONE. Both new modules require their genuine compile, same-object replay, full imported audit, and final preservation records.");
 const ownerFields=["base_commit","root_host_review","fresh_carrier_clearance","owner_review_82","owner_review_295","owner_review_356"];
 const ownerGate=x=>x.state==="ROOT_BOUND_ONE_CURRENT323_FOR_N4_SPATIAL"&&ownerFields.every(k=>typeof x[k]==="string"&&/^[0-9a-f]{40}$/.test(x[k]));
 check("Independent inactive-owner-field data model rejects template",ownerGate(activation)===false);
 for(const field of ownerFields){const hypothetical={...activation,state:"ROOT_BOUND_ONE_CURRENT323_FOR_N4_SPATIAL"};for(const k of ownerFields)hypothetical[k]="1".repeat(40);hypothetical[field]=null;const rejected=!ownerGate(hypothetical);fixtures.push({name:"missing_"+field,result:rejected?"REJECTED":"UNEXPECTED_PASS",qualification:"JavaScript schema model only; these are not actual authorization records."});check("Null actual authority rejected in schema model "+field,rejected);}
 const passedFixture={...activation,state:"ROOT_BOUND_ONE_CURRENT323_FOR_N4_SPATIAL"};for(const k of ownerFields)passedFixture[k]="1".repeat(40);
 check("Schema model separates valid shape from genuine Root authority",ownerGate(passedFixture)===true);
 const findings=[
 {name:"Owner356 exact component and current323 host control",result:"PASS",details:"The selected immutable component and host source/control are cleared in this review. This owner review supplies the requested owner_review_356 evidence only after Root binds its genuine report. It is not a workflow activation, current carrier intake, runtime authentication, or native acceptance."},
 {name:"No payload correction",result:"PASS",details:"The selected source, audit, component controller, host, spec, workflow and inactive bindings are unchanged. The reviewer corrected only a field-shape assumption in its earlier component checker; the failed reviewer result and exact correction are retained separately."},
 {name:"Whole current323 to local historical320",result:"PASS",details:"The host has one current carrier route17953300472. It validates the complete current ZIP/binding and all462 original members, then resolves only original/compact320.zip. It does not call a historical artifact endpoint or install323's native objects."},
 {name:"Exact native dependency and resource boundary",result:"PASS",details:"The unchanged component restores the admitted31725-object60-file context with exact R95 runtime. The two selected leaves share only Foundation semantically; no old module is compiled, replayed or audited. Cumulative1190wall/CPU per target, aggregate1800, outer1200, audit60, cleanup3, eightGiB and one thread remain literal."},
 {name:"Actual auxiliary product",result:"PASS",details:"N4's actual compile alone receives -i and must create a nonempty protected .ilean. The complete actual product and receipt are kept outside strict66 context and survive the outer collector. No Foundation.ilean is synthesized."},
 {name:"Source and current identity gate",result:"PASS",details:"Exact11source records, host/spec/workflow identities, clean sole base, exactly two activation paths, three owner report references and current source/run/job metadata are required before intake. Host job_key correctly binds the component's GITHUB_JOB expectation."},
 {name:"Original evidence and failure preservation",result:"PASS",details:"Native cleanup and stage closures remain in the immutable engine. Whole current and historical carrier, materialized inputs, complete child source/object/stage evidence and N4 auxiliary records are kept; partial inventory is explicitly qualified. Both collection and upload are always steps."},
 {name:"Independent reproduction versus execution",result:"PASS",details:"The existing84-check host peer verifier is executed and reproduces its complete report exactly, including its source-constructor103 reproduction. Additional independent checks inspect material owner, carrier, resource, source and collection guards. Only cloud JavaScript ran; no Python AST, actual ZIP authentication, native command, provider original acquisition or reference mutation was performed."},
 {name:"Remaining actual activation obligations",result:"PENDING_ACTUAL_BINDING",details:"Root must bind this genuine356 receipt together with authentic82-successor358 and295 receipts, current base/host review and fresh-carrier clearance, then preserve exact clean two-path activation. Actual hosted Python preflight, current carrier/runtime authentication, single authorized new native execution and separate original admission remain future events."}
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-owner356-reserved-n4-spatial-current323-host-review-v1",status:failed.length?"FAIL":"PASS_OWNER356_SOURCE_CONTROL_NO_CORRECTION",reviewer:"verification_route",owner_control_field:"owner_review_356",host_index:expected.packet,component_index:U.pin(componentRecords.index),independent_checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,checks,findings_count:findings.length,findings,host_peer_reproduction:{checks:84,whole_report:U.pin(peerRaw),whole_bytes_exact:peerRaw===records.peer_checks},selected:packet.host,unchanged_component:packet.unchanged_component,scope:packet.scope,current_transport:packet.current_transport,historical_input:packet.historical_input,native_resource_limits:spec.native_limits,per_module_limits:spec.component.per_module_limits,per_stage_limits:spec.component.per_stage_limits,owner_activation_template:activation,negative_schema_fixtures:fixtures,execution:{cloud_javascript:true,Python:false,AST:false,host:false,Lean:false,native:0,provider_originals:0,reference_mutations:0,workflow_dispatches:0},claim_limit:"Exact source/control owner review only; no actual host execution or current native acceptance."};
}
)(input.host,input.component);
 return (function combineOwner356(component,host) {
 const success=component.failed===0&&host.failed===0;
 return {
  schema:"p196-owner356-reserved-n4-spatial-complete-control-review-v1",
  status:success?"PASS_OWNER356_SOURCE_CONTROL_NO_PAYLOAD_CORRECTION":"FAIL",
  owner_control_field:"owner_review_356",
  reviewer:"verification_route",
  independent_checks:component.independent_checks+host.independent_checks,
  passed:component.passed+host.passed,
  failed:component.failed+host.failed,
  findings_count:component.findings_count+host.findings_count,
  source_control_correction_required:!success,
  selected_component_index:component.reviewed_index,
  selected_host_index:host.host_index,
  selected_host:host.selected,
  component_source_control:component,
  current323_host_control:host,
  actual_reproductions:{component_author375:component.current_author_reproduction,host_peer84:host.host_peer_reproduction},
  source_review_reuse:"SpatialR1 source07931447 and full9 audit a950 remain exact; existing independent187+22 and Root replay are bound, not replaced. N4 full7 source673f is bound exactly; this control review does not create a new mathematical source proof.",
  supersession:"The concrete host source/workflow obligation listed in the earlier component-only review is now addressed by the current323 host review. Actual bound execution identities, genuine other-owner permissions and live carrier/runtime authentication remain required.",
  authorization_scope:"This report is the requested genuine logical356 owner-control review for the exact selected component and current323 host. Root alone may bind it into owner_review_356 after confirming authentic other-owner receipts and the fresh-carrier reservation. It does not itself mutate an activation/ref or dispatch a run.",
  actual_pending:["Authentic owner82 successor358 and owner295 receipts","Root current base/host review and sole fresh-carrier clearance","Exact clean two-path activation","Actual Python syntax/import preflight and full current323/nested320/runtime authentication","One authorized six-stage new native attempt with complete original evidence","Separate final mathematical/native admission"],
  execution:{cloud_javascript:true,Python:false,AST:false,host:false,Lean:false,native:0,provider_originals:0,reference_mutations:0,workflow_dispatches:0}
 };
})(component,host);
}
