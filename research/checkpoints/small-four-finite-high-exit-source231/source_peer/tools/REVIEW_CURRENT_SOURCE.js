
function verifySmallFourSource231(files,manifest,descriptor,H,U,makeStrictReview){
 const rows=[],checks=(id,pass,evidence={})=>{rows.push({id,pass:!!pass,evidence});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>H.fingerprint(s);
 const src=files["draft/OneEightLow111SmallFourFiniteExit.lean"];
 const audit=files["draft/OneEightLow111SmallFourFiniteExitAudit.lean"];
 for(const row of manifest.files){
   const actual=pin(files[row.path]);
   checks("whole:"+row.path,actual.bytes===row.bytes&&actual.sha256===row.sha256&&actual.git_blob_sha1===row.git_blob_sha1,{actual,expected:row});
 }
 checks("31 complete candidate bodies",Object.keys(files).length===31&&manifest.files.length===31);
 checks("current source full pin",eq(pin(src),{bytes:25918,sha256:"58c5913d3b8765a2fd2a6889fb906913bf9b5cd8275d2be94d0d2958050169df",git_blob_sha1:"4ff695d9dcdc9a012815426849537d570baa3fd9",mode:"100644"}));
 checks("current audit full pin",eq(pin(audit),{bytes:26581,sha256:"2d5739f834a40522da9c49dbe3530bcabd8691a839fa73e25f3bfcb2c145affa",git_blob_sha1:"65c19c0485990942bab6c94a4d57dda036647a63",mode:"100644"}));
 const ds=U.decls(src),da=U.decls(audit),dp=U.decls(files["reference/OneEightLow111SmallSurvivorSuccessor.lean"]);
 const dn=U.decls(files["reference/NineMatchedAncestorPorts.lean"]),dc=U.decls(files["reference/ActualAncestorPhaseClosure.lean"]);
 const definitionNames=new Set([...ds.filter(x=>x.kind==="def").map(x=>x.name),...dp.filter(x=>x.kind==="def").map(x=>x.name),"Matched","LowerMismatch","UpperMismatch"]);
 const definitions=[...ds,...dp,...dn,...dc].filter(x=>x.kind==="def"&&definitionNames.has(x.name));
 const R=makeStrictReview(U,definitions);
 checks("16 exact source definition templates",definitions.length===16&&new Set(definitions.map(x=>x.name)).size===16);
 const pubs=ds.filter(x=>x.kind==="theorem"&&!x.private);
 checks("three public and three literal declarations",pubs.length===3&&da.length===3);
 const expected=[
  ["same_small_pair_low010_finite_high_exit",18],
  ["same_small_four_low011_finite_support",18],
  ["same_small_low110_four_finite_high_exit",17]];
 const explode=t=>t.groups.flatMap(g=>g.names.map(name=>({name,delimiter:g.delimiter,type:g.type})));
 const literalDetails=[];
 for(let i=0;i<expected.length;i++){
  const s=pubs[i],a=da[i],st=R.binders(s.header),at=R.binders(a.header),sb=explode(st),ab=explode(at);
  checks("public/literal arity:"+expected[i][0],s.name===expected[i][0]&&a.name==="literal_"+s.name&&sb.length===expected[i][1]&&ab.length===expected[i][1],{source:sb.length,literal:ab.length});
  const result=R.compare(st.result,at.result);
  checks("full strict scoped result:"+s.name,result.pass,{arithmetic_normalization:false,capture_avoiding:true,source_expansions:result.source_expansions,literal_expansions:result.literal_expansions});
  const argumentsDetail=[];
  sb.forEach((b,j)=>{
    const c=R.compare(b.type,ab[j].type),pass=b.name===ab[j].name&&b.delimiter===ab[j].delimiter&&c.pass;
    checks("argument:"+s.name+":"+b.name,pass,{source_type:b.type,literal_type:ab[j].type});
    argumentsDetail.push({name:b.name,source_type:b.type,literal_type:ab[j].type,pass});
  });
  checks("all literal propositions expanded:"+s.name,result.literal_expansions.length===0&&ab.every(x=>R.expanded(x.type).expansions.length===0));
  const actualBody=a.body.replace(/\s+/g," ").trim();
  checks("direct same theorem application:"+s.name,actualBody==="by exact "+s.name+" "+st.args.join(" "),{actual:actualBody});
  literalDetails.push({name:s.name,arity:sb.length,source_header:s.header,literal_header:a.header,arguments:argumentsDetail,
   source_result:st.result,literal_result:at.result,result_pass:result.pass,
   canonical_source_ast:pin(JSON.stringify(result.source_ast)),canonical_literal_ast:pin(JSON.stringify(result.literal_ast)),
   source_expansions:result.source_expansions,literal_expansions:result.literal_expansions});
 }
 const final=pubs[2],parent=dp.find(x=>x.name==="same_small_low110_surviving_next_support"),ft=U.telescope(final.header),pt=U.telescope(parent.header),fa=U.leanTypeAST(ft.result);
 checks("original17 telescope byte exact",ft.telescope===pt.telescope,{parent_header:parent.header,current_header:final.header});
 checks("complete original228 conclusion retained as first conjunct",fa.op==="∧"&&eq(fa.left,U.leanTypeAST(pt.result)),{parent_result:pt.result});
 checks("one same original17 supplier call",final.body.split("same_small_low110_surviving_next_support").length-1===1&&/P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state/.test(final.body));
 const reuse=JSON.parse(files["EXACT_HELPER_REUSE.json"]);
 checks("seven copied helpers zero new credit",reuse.length===7&&reuse.every(x=>x.new_math_credit===0));
 for(const row of reuse){
   const path=Object.keys(files).find(p=>p.startsWith("reference/")&&pin(files[p]).git_blob_sha1===row.origin.git_blob_sha1);
   const supplier=path&&U.decls(files[path]).find(x=>x.name===row.name),current=ds.find(x=>x.name===row.name);
   checks("exact copied helper:"+row.name,!!supplier&&supplier.block===current.block&&current.block===row.complete_body,{reference:path,reference_pin:path&&pin(files[path])});
 }
 const delta=JSON.parse(files["PREFREEZE_ALIAS_NORMALIZATION.json"]),draft=files["history/DRAFT1_SOURCE.lean.txt"],ops=delta.operations;
 checks("single 53-byte proactive alias insertion",ops.length===1&&pin(src).bytes-pin(draft).bytes===53&&ops[0].new===ops[0].old.replace("\n    have smallA", "\n    change T i=(U i+carry U i)%10+(U i+a)%10 at step\n    have smallA"));
 let forward=draft,backward=src;
 for(const op of ops){checks("delta unique forward occurrence",forward.split(op.old).length-1===op.occurrences);forward=forward.replace(op.old,op.new);}
 for(const op of [...ops].reverse()){checks("delta unique inverse occurrence",backward.split(op.new).length-1===op.occurrences);backward=backward.replace(op.new,op.old);}
 checks("complete source forward",forward===src);
 checks("complete source inverse",backward===draft);
 checks("draft/current/audit pins in delta",eq(pin(draft),delta.before)&&eq(pin(src),delta.after)&&eq(pin(audit),delta.audit));
 const dd=U.decls(draft);
 checks("same declaration order after normalization",eq(ds.map(x=>x.name),dd.map(x=>x.name)));
 for(const decl of ds){
   const before=dd.find(x=>x.name===decl.name);
   checks("unchanged header:"+decl.name,decl.header===before.header);
   if(decl.name!=="same_small_four_low011_finite_support")checks("unchanged other declaration:"+decl.name,decl.block===before.block);
 }
 const sourceCommands=pubs.flatMap(x=>[["check",x.name],["print axioms",x.name]]);
 const auditCommands=da.flatMap(x=>[["check",x.name],["print axioms",x.name]]);
 const commands=s=>[...s.matchAll(/^#(check|print axioms)\s+(\S+)\s*$/gm)].map(m=>[m[1],m[2]]);
 checks("six exact source commands",eq(commands(src),sourceCommands)&&eq(sourceCommands,descriptor.query_inventory.source));
 checks("six exact audit commands",eq(commands(audit),auditCommands)&&eq(auditCommands,descriptor.query_inventory.audit));
 checks("no extra source commands",src.split("\n").filter(x=>/^#/.test(x)).length===6);
 checks("no extra audit commands",audit.split("\n").filter(x=>/^#/.test(x)).length===6);
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 checks("sole repaired228 project import",eq(imports(src),["OneEightLow111SmallSurvivorSuccessor"]));
 checks("literal imports exact current source only",eq(imports(audit),["OneEightLow111SmallFourFiniteExit"]));
 for(const [name,s] of [["source",src],["literal",audit]]){
   checks("no placeholders or postulates:"+name,!/\b(sorry|admit|sorryAx)\b/.test(s)&&!/^(?:axiom|opaque|unsafe|noncomputable)\b/m.test(s));
   checks("no linter suppression:"+name,!/set_option\s+linter\./.test(s));
 }
 const dependency=JSON.parse(files["DEPENDENCY_STATUS.json"]);
 checks("current repaired228 body pin",pin(files["reference/OneEightLow111SmallSurvivorSuccessor.lean"]).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f");
 checks("unchanged full228 audit pin",pin(files["reference/OneEightLow111SmallSurvivorSuccessorAudit.lean"]).git_blob_sha1==="a7a035a93585db5c063a657a3c6ad6c4631e70c1");
 checks("whole retained genuine repair peer",pin(files["reference/PARENT228_REPAIR_PEER.json"]).git_blob_sha1==="00fdf6b198a83536415891c439762330321939d4");
 checks("source-only parent and no accepted object asserted",dependency.accepted_object===null&&dependency.import_status==="REPAIRED_SOURCE_ONLY_PENDING_NATIVE"&&dependency.imported229===false);
 checks("candidate peer/native placeholders remain historical null",descriptor.independent_current_source_peer===null&&descriptor.native_admission===null);
 checks("source public arities descriptor exact",eq(descriptor.public_interfaces.map(x=>[x.name,x.arity]),expected));
 const failures=rows.filter(x=>!x.pass);
 return {schema:"p196-small-four-current-independent-comparisons-v1",reviewer:"/root/cap_continuation",candidate_author:"/root/audit_existing",
  status:failures.length?"FAIL_CURRENT_REVIEW":"PASS_CURRENT_SOURCE_DATA",checks:rows,check_count:rows.length,failed:failures.length,
  full_literal_details:literalDetails,definition_templates:definitions.map(x=>({name:x.name,header:x.header,body:x.body})),
  copied_helpers_new_credit:0,execution:{native:0,provider:0,old_author_suite:0,author_literal_regeneration:0,environment_probe:0,ref_mutation:0}};
}
