
function verifySmallSevenSource232(files,manifest,descriptor,H,U,makeStrictReview){
 const rows=[],add=(id,pass,evidence={})=>rows.push({id,pass:!!pass,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>H.fingerprint(s);
 const src=files["draft/OneEightLow111SmallSevenLowerFour.lean"],audit=files["draft/OneEightLow111SmallSevenLowerFourAudit.lean"];
 for(const r of manifest.files){const a=pin(files[r.path]);add("whole:"+r.path,a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1,{actual:a,expected:r});}
 add("29 complete candidate bodies",manifest.files.length===29&&Object.keys(files).length===29);
 add("current source full identity",eq(pin(src),{bytes:15539,sha256:"0b8a46f477bd77c13169a9733e195b3418dc2d24887d824fb54e6a270a72e4f5",git_blob_sha1:"7c1bd11bc41ec5dfd63e5e7e73283edd30d8deae",mode:"100644"}));
 add("current full audit identity",eq(pin(audit),{bytes:11737,sha256:"d8fa4b4db8fb09b0484c5b092023bc2f2bd3a97665a5d8a17efb1d6f65b731c6",git_blob_sha1:"2b9006f996bd88f4be93daa50a5af565a0298ada",mode:"100644"}));
 const ds=U.decls(src),da=U.decls(audit),dp=U.decls(files["reference/OneEightLow111SmallSurvivorSuccessor.lean"]);
 const dn=U.decls(files["reference/NineMatchedAncestorPorts.lean"]),dc=U.decls(files["reference/ActualAncestorPhaseClosure.lean"]);
 const names=new Set([...ds.filter(x=>x.kind==="def").map(x=>x.name),...dp.filter(x=>x.kind==="def").map(x=>x.name),"Matched","LowerMismatch","UpperMismatch"]);
 const defs=[...ds,...dp,...dn,...dc].filter(x=>x.kind==="def"&&names.has(x.name)),R=makeStrictReview(U,defs);
 add("11 exact definition templates",defs.length===11&&new Set(defs.map(x=>x.name)).size===11);
 const pubs=ds.filter(x=>x.kind==="theorem"&&!x.private),expected=[["same_small_seven_low011_lower_four",18],["same_small_low110_seven_reduction",17]],details=[];
 add("two public and two literal endpoints",pubs.length===2&&da.length===2);
 const expandBinders=t=>t.groups.flatMap(g=>g.names.map(name=>({name,delimiter:g.delimiter,type:g.type})));
 for(let i=0;i<2;i++){
  const s=pubs[i],a=da[i],st=R.binders(s.header),at=R.binders(a.header),sb=expandBinders(st),ab=expandBinders(at);
  add("exact endpoint and arity:"+s.name,s.name===expected[i][0]&&a.name==="literal_"+s.name&&sb.length===expected[i][1]&&ab.length===expected[i][1]);
  const compared=R.compare(st.result,at.result);
  add("full strict literal result:"+s.name,compared.pass,{source_expansions:compared.source_expansions,literal_expansions:compared.literal_expansions,arithmetic_normalization:false,capture_avoiding:true});
  const args=sb.map((b,j)=>{const c=R.compare(b.type,ab[j].type),pass=b.name===ab[j].name&&b.delimiter===ab[j].delimiter&&c.pass;
    add("argument:"+s.name+":"+b.name,pass,{source_type:b.type,literal_type:ab[j].type});
    return {name:b.name,source_type:b.type,literal_type:ab[j].type,pass};
  });
  add("all literal aliases expanded:"+s.name,compared.literal_expansions.length===0&&ab.every(b=>R.expanded(b.type).expansions.length===0));
  const body=a.body.replace(/\s+/g," ").trim();
  add("exact full-argument application:"+s.name,body==="by exact "+s.name+" "+st.args.join(" "),{body});
  details.push({name:s.name,arity:sb.length,source_header:s.header,literal_header:a.header,arguments:args,source_result:st.result,literal_result:at.result,result_pass:compared.pass,source_ast:pin(JSON.stringify(compared.source_ast)),literal_ast:pin(JSON.stringify(compared.literal_ast)),source_expansions:compared.source_expansions,literal_expansions:compared.literal_expansions});
 }
 const final=pubs[1],parent=dp.find(x=>x.name==="same_small_low110_surviving_next_support"),ft=U.telescope(final.header),pt=U.telescope(parent.header),ast=U.leanTypeAST(ft.result);
 add("original17 telescope byte exact",ft.telescope===pt.telescope,{parent_header:parent.header,current_header:final.header});
 add("whole original228 result first conjunct",ast.op==="∧"&&eq(ast.left,U.leanTypeAST(pt.result)),{parent_result:pt.result});
 add("one complete same original17 supplier call",final.body.split("same_small_low110_surviving_next_support").length-1===1&&/P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state/.test(final.body));
 const reuse=JSON.parse(files["EXACT_HELPER_REUSE.json"]);
 add("six exact helpers zero new credit",reuse.length===6&&reuse.every(x=>x.new_math_credit===0));
 for(const item of reuse){
  const path=Object.keys(files).find(p=>p.startsWith("reference/")&&pin(files[p]).git_blob_sha1===item.origin.git_blob_sha1);
  const supplier=path&&U.decls(files[path]).find(x=>x.name===item.name),current=ds.find(x=>x.name===item.name);
  add("copied helper:"+item.name,!!supplier&&current.block===supplier.block&&current.block===item.body,{reference:path,origin:item.origin});
 }
 const delta=JSON.parse(files["PREFREEZE_EMISSION_PROOF_DELTA.json"]),draft=files["history/DRAFT1_SOURCE.lean.txt"],op=delta.operation,dd=U.decls(draft);
 add("exact one30-byte emission-proof normalization",pin(src).bytes-pin(draft).bytes===30&&op.old==="    refine ⟨nextBase,lower,narrowed,nextMatched,?_⟩\n    omega\n"&&op.new==="    refine ⟨nextBase,lower,narrowed,nextMatched,?_⟩\n    simpa only [baseOne] using emission\n");
 add("unique old proof span",draft.split(op.old).length-1===op.occurrences&&op.occurrences===1);
 add("unique current proof span",src.split(op.new).length-1===1);
 add("complete forward source image",draft.replace(op.old,op.new)===src);
 add("complete inverse source image",src.replace(op.new,op.old)===draft);
 add("delta before/current pins exact",eq(pin(draft),delta.before)&&eq(pin(src),delta.after));
 add("declaration order exact",eq(ds.map(x=>x.name),dd.map(x=>x.name)));
 for(const decl of ds){
  const old=dd.find(x=>x.name===decl.name);add("all headers unchanged:"+decl.name,decl.header===old.header);
  if(decl.name!=="same_small_low110_seven_reduction")add("other declaration unchanged:"+decl.name,decl.block===old.block);
 }
 add("audit unchanged after prefreeze term correction",descriptor.prefreeze_history.audit_changes===0&&descriptor.audit.git_blob_sha1===pin(audit).git_blob_sha1);
 const query=s=>[...s.matchAll(/^#(check|print axioms)\s+(\S+)\s*$/gm)].map(m=>[m[1],m[2]]);
 const sq=pubs.flatMap(x=>[["check",x.name],["print axioms",x.name]]),aq=da.flatMap(x=>[["check",x.name],["print axioms",x.name]]);
 add("four exact source outputs",eq(query(src),sq)&&eq(sq,descriptor.query_inventory.source));
 add("four exact full literal outputs",eq(query(audit),aq)&&eq(aq,descriptor.query_inventory.audit));
 add("no extra source directives",src.split("\n").filter(x=>/^#/.test(x)).length===4);
 add("no extra literal directives",audit.split("\n").filter(x=>/^#/.test(x)).length===4);
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 add("source sole repaired228 import",eq(imports(src),["OneEightLow111SmallSurvivorSuccessor"]));
 add("audit sole current232 import",eq(imports(audit),["OneEightLow111SmallSevenLowerFour"]));
 for(const [name,s] of [["source",src],["literal",audit]]){
  add("no placeholders or postulates:"+name,!/\b(sorry|admit|sorryAx)\b/.test(s)&&!/^(?:axiom|opaque|unsafe|noncomputable)\b/m.test(s));
  add("no linter suppression:"+name,!/set_option\s+linter\./.test(s));
 }
 const dep=JSON.parse(files["DEPENDENCY_STATUS.json"]);
 add("exact repaired228 source",pin(files["reference/OneEightLow111SmallSurvivorSuccessor.lean"]).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f");
 add("exact full228 audit",pin(files["reference/OneEightLow111SmallSurvivorSuccessorAudit.lean"]).git_blob_sha1==="a7a035a93585db5c063a657a3c6ad6c4631e70c1");
 add("complete parent source peer retained",pin(files["reference/PARENT228_REPAIR_PEER.json"]).git_blob_sha1==="00fdf6b198a83536415891c439762330321939d4");
 add("no invented parent object or execution",dep.actual_parent_object===null&&dep.accepted_object===null&&dep.native===0);
 add("candidate source/native placeholders remain historical null",descriptor.independent_current_source_peer===null&&descriptor.native_admission===null);
 add("public interfaces descriptor exact",eq(descriptor.public_interfaces.map(x=>[x.name,x.arity]),expected));
 return {schema:"p196-cap232-current-independent-source-comparisons-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_SOURCE_DATA":"FAIL_CURRENT_SOURCE_DATA",reviewer:"/root/cap_continuation",author:"/root/audit_existing",check_count:rows.length,failed:rows.filter(x=>!x.pass).length,checks:rows,full_literal_details:details,definition_templates:defs.map(x=>({name:x.name,header:x.header,body:x.body})),execution:{native:0,provider:0,author126:0,author23:0,author_literal_generator:0,old_suites:0,environment_probe:0,ref_mutation:0}};
}
