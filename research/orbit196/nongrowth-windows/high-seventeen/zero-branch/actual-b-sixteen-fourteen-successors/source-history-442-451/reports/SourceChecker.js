function checkActualQ14ThreeSuccessors436(input,U) {
 const checks=[],bodies=[],add=(label,pass,detail)=>checks.push({label,pass:pass===true,...(detail===undefined?{}:{detail})});
 const id=body=>U.rawIdentity(U.utf8Encode(body,33554432)),git=r=>r.computed_git_blob||r.git_blob;
 const same=(a,b)=>a.bytes===b.bytes&&git(a)===git(b)&&a.sha256===b.sha256;
 const norm=s=>s.replace(/\s+/g," ").trim();
 function authenticate(label,w){const actual=id(w.body),pass=same(actual,w.record);bodies.push({label,pass,expected:w.record,actual});return pass;}
 function unwrap(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let k=0;k<s.length;k++){if(s[k]==="(")d++;else if(s[k]===")")d--;if(d===0&&k<s.length-1){whole=false;break;}}if(!whole||d)break;s=s.slice(1,-1).trim();}return s;}
 function split(s,t){s=unwrap(s);let d=0,start=0,out=[];for(let k=0;k<s.length;k++){if("([{".includes(s[k]))d++;else if(")]}".includes(s[k]))d--;if(d===0&&s.startsWith(t,k)){out.push(s.slice(start,k).trim());start=k+t.length;k+=t.length-1;}}out.push(s.slice(start).trim());return out;}
 const sub=s=>s.replace(/\b(?:f|L|i)\b/g,x=>({f:"ff",L:"W",i:"10"}[x]));
 add("whole exact230-body parent input",authenticate("parent complete input",input.parent_input)&&git(input.parent_input.record)==="fadda93ba9c266b7f1099116f63b2f35eb398307");
 const parentInput=JSON.parse(input.parent_input.body),pool={...parentInput.pool};
 let duplicates=true;
 for(const [key,w] of Object.entries(input.pool)){if(pool[key]&&pool[key].body!==w.body)duplicates=false;pool[key]=w;}
 add("duplicate pool identities preserve literal bodies",duplicates);
 for(const [key,w] of Object.entries(pool)){authenticate(key,w);if(key!==git(w.record))bodies.push({label:"wrong pool key "+key,pass:false});}
 add("all complete pooled bodies authenticated",bodies.every(x=>x.pass));
 add("whole unique-body count",Object.keys(pool).length===input.whole_body_count);
 const get=role=>pool[input.roles[role]],value=role=>JSON.parse(get(role).body);
 const source=get("source"),audit=get("audit"),oldSource=get("actual_parent_source"),oldAudit=get("actual_parent_audit");
 const M=value("operand_map"),First=value("first_complete");
 const decl=Function(get("declaration_parser").body+";return declaration;")();
 const args=Function(get("argument_parser").body+";return splitArgs;")();
 const p=decl(source.body,input.endpoint),old=decl(oldSource.body,input.parent_endpoint),au=decl(audit.body,"audit_"+input.endpoint);
 add("exact selected source",git(source.record)==="ff48c9306d368534432bfe8ebad525a600b764c8");
 add("exact selected audit",git(audit.record)==="85bfcafc82aa05cb4925d61fe0cd7886484478b3");
 add("exact actual no-four donor",git(oldSource.record)==="2a86de14a6b895b8efd06aefde0fd12937235ebc"&&git(oldAudit.record)==="1852ee6c2363f71af5f545323a055b59e108af03");
 add("literal original seven explicit binders",p.header===old.header&&p.args.join("|")==="t|W|f|ht|hf|hRoom|hPrefix");
 add("original13 plus existing three returned conditions",M.original_caller_arity===13&&M.fully_applied_audit_arity===16&&M.new_caller_hypotheses.length===0);
 add("literal six arrows, SAME lets and three conditions",p.result.startsWith(M.original_outer)&&old.result.startsWith(M.original_outer));
 const oldTail=old.result.slice(M.original_outer.length),newTail=p.result.slice(M.original_outer.length),parts=split(newTail,"∧");
 add("five complete result branches",parts.length===5);
 add("whole donor result preserved first",unwrap(parts[0])===unwrap(oldTail)&&M.whole_parent_result===oldTail);
 add("whole result map",M.complete_result===p.result);
 add("whole parsed proof map",M.parsed_public_proof===p.proof);
 const expectedGuard="_root_.Direct196Nongrowth.DoubleLowGuard (s 14) (carry s 14+backCarry s (N+1) 15) (carry v 14+backCarry v (N+1) 15)";
 add("actual guard14 returned",norm(parts[1])===expectedGuard);
 const raw={};
 for(const role of ["dh14","dh15","dh16"]){
   const w=get(role+"_source"),module=w.body.match(/^namespace (.+)$/m)[1],names=Array.from(w.body.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)).map(x=>x[1]);
   add(role+" one exact public endpoint",names.length===1);
   raw[role]={body:w.body,module,endpoint:names[0],decl:decl(w.body,names[0])};
   add(role+" exact original60 interface",raw[role].decl.args.length===60&&raw[role].decl.header===raw.dh14.decl.header);
   add(role+" operand names",JSON.stringify(raw[role].decl.args)===JSON.stringify(M.raw_interfaces[role].original_args));
   const call=raw[role].module+"."+raw[role].endpoint;
   add(role+" one literal whole call",p.proof.includes(M.raw_calls[role])&&p.proof.split(call).length===2);
   const at=M.raw_calls[role].indexOf(call)+call.length;
   add(role+" all60 original arguments",JSON.stringify(args(M.raw_calls[role].slice(at)))===JSON.stringify(M.ordered_raw_arguments.map(x=>x.actual_term)));
 }
 add("three distinct source calls",new Set(Object.values(raw).map(x=>x.module+"."+x.endpoint)).size===3);
 add("three exact supplied sources",git(get("dh14_source").record)==="fdcba949d7a3ed721f66ab181d58734fc1a9a42b"&&git(get("dh15_source").record)==="112b9966026ec31667d5e422f0e229263982bccd"&&git(get("dh16_source").record)==="fa71d2fe5f94106ca65a71da6840a599e28e7f0b");
 const actualTerms=args(M.literal_raw60_argument_block);
 add("materialized60 argument map",actualTerms.length===60&&M.ordered_raw_arguments.length===60);
 for(let k=0;k<60;k++)add("ordered operand "+(k+1),M.ordered_raw_arguments[k].position===k+1&&M.ordered_raw_arguments[k].actual_term===actualTerms[k]&&["dh14","dh15","dh16"].every(r=>M.ordered_raw_arguments[k][r+"_binder"]===raw[r].decl.args[k]));
 add("eight literal SAME map callbacks",actualTerms.filter(t=>t==="(fun _ _ => rfl)").length===8);
 add("SAME f L i and row operands",actualTerms[0]==="ff"&&actualTerms[1]==="a"&&actualTerms[2]==="e"&&actualTerms[3]==="d"&&actualTerms[4]==="W"&&actualTerms[5]==="10"&&actualTerms[27]==="u"&&actualTerms[28]==="r"&&actualTerms[29]==="q"&&actualTerms[30]==="s"&&actualTerms[47]==="v");
 add("last original branch operands",actualTerms.slice(-4).join("|")==="hQEleven|hFollowingGuard|hDSixteen|hQFourteen");
 const expectedImports=[input.parent_module,raw.dh14.module,raw.dh15.module,raw.dh16.module].map(x=>"import "+x);
 add("four exact imports",JSON.stringify(source.body.match(/^import .+$/gm))===JSON.stringify(expectedImports));
 const shapes={};
 for(const role of ["dh14","dh16"]){
  const full=split(raw[role].decl.result,"∧"),imp=split(full[1],"→"),fields=split(imp[1],"∧"),guard=split(fields[fields.length-1],"→");
  shapes[role]={condition:imp[0],payload:imp[1],guard:guard[0],guarded:guard[1],projection:".2".repeat(fields.length-1)};
 }
 const all15=split(raw.dh15.decl.result,"∧"),im15=split(all15[1],"→"),base15=split(all15[0],"∧"),baseImp15=split(base15[1],"→");
 shapes.dh15={condition:im15[0],payload:baseImp15[1],guard:im15[1],guarded:im15[2]};
 add("stronger15 retains complete bc534",unwrap(all15[0])===unwrap(decl(get("dh15_base_source").body,input.dh15_base_endpoint).result));
 for(const [j,role] of ["dh14","dh15","dh16"].entries()){
  const branch=split(parts[j+2],"→"),payload=split(branch[1],"∧"),shape=shapes[role];
  add(role+" exact conditional inlet",norm(branch[0])===norm(sub(shape.condition)));
  add(role+" two full returned payloads",payload.length===2);
  add(role+" complete unguarded payload",unwrap(payload[0])===unwrap(sub(shape.payload)));
  add(role+" complete applied guard consequence",unwrap(payload[1])===unwrap(sub(shape.guarded)));
  add(role+" exact SAME guard type",norm(sub(shape.guard)).replaceAll("(10+4)","14").replaceAll("(10+5)","15").replaceAll("(W+4)","(N+1)")===expectedGuard);
 }
 add("DH14 exact two-field guard projection",shapes.dh14.projection===".2"&&p.proof.includes("exact ⟨hPorts,hPorts.2 hGuard14⟩"));
 add("DH15 base and stronger projections",p.proof.includes("exact ⟨hFifteen.1.2 hDH15,hFifteen.2 hDH15 hGuard14⟩"));
 add("DH16 exact eleven-field guard projection",shapes.dh16.projection===".2.2.2.2.2.2.2.2.2.2"&&p.proof.includes("exact ⟨hPorts,hPorts.2.2.2.2.2.2.2.2.2.2 hGuard14⟩"));
 add("single existing actual application",p.proof.includes(M.old_actual_call)&&p.proof.split(input.parent_module+"."+input.parent_endpoint).length===2);
 add("literal donor SAME frame",p.proof.includes(M.literal_common_frame)&&old.proof.includes(M.literal_common_frame));
 add("literal donor guard14 block",p.proof.includes(M.literal_guard14_block)&&old.proof.includes(M.literal_guard14_block));
 add("parent and guard in result constructor",p.proof.includes("refine ⟨hOld,hGuard14,?_,?_,?_⟩"));
 add("six literal helper names",JSON.stringify(Array.from(source.body.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)).map(x=>x[1]))===JSON.stringify(M.copied_helper_names)&&M.copied_helper_names.length===6);
 for(const name of M.copied_helper_names){
  const d=decl(source.body,name),o=decl(oldSource.body,name);
  add("literal helper "+name,d.type===o.type&&d.proof===o.proof);
 }
 add("whole helper block literal",source.body.includes(M.copied_helper_block)&&oldSource.body.includes(M.copied_helper_block));
 add("no new public solver or unfold",!/\b(?:omega|aesop|linarith|nlinarith|simp_all|unfold)\b/.test(p.proof));
 add("no proof placeholder or new axiom",!/\b(?:sorry|admit|unsafe)\b|^axiom /m.test(source.body));
 add("one public theorem",JSON.stringify(Array.from(source.body.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)).map(x=>x[1]))===JSON.stringify([input.endpoint]));
 add("source options unchanged",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.body.includes(x)&&oldSource.body.includes(x)));
 add("literal full imported audit type",au.type===p.type);
 add("audit selected import",audit.body.startsWith("import "+input.module+"\n"));
 const actualCall=input.module+"."+input.endpoint,callAt=au.proof.indexOf(actualCall)+actualCall.length;
 add("audit all16 explicit arguments",args(au.proof.slice(callAt)).join("|")==="t|W|f|ht|hf|hRoom|hPrefix|hPal|hF7|hF8|hF9|hF10|hF11|hQEleven|hDSixteen|hQFourteen");
 add("audit original arrow introductions",au.proof.includes("intro hPal hF7 hF8 hF9 hF10 hF11\n  dsimp only\n  intro hQEleven hDSixteen hQFourteen"));
 add("audit no new solver",!/\b(?:omega|aesop|linarith|nlinarith|unfold)\b/.test(au.proof));
 add("one full audit axiom query",JSON.stringify(audit.body.match(/^#print axioms .+$/gm))===JSON.stringify(["#print axioms audit_"+input.endpoint]));
 for(const role of ["creation_inverse","donor_inverse"]){
  const V=value(role);
  add(role+" complete2/2/2 counts",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.pairs.length===2&&V.stages.length===2);
  for(const [key,w] of Object.entries(V.pool))add(role+" whole inverse body "+key,authenticate(role+" "+key,w)&&key===git(w.record));
  for(let k=0;k<2;k++){
   const pair=V.pairs[k],stages=V.stages.filter(x=>x.pair===k),before=V.pool[git(pair.before)].body,after=V.pool[git(pair.after)].body;let now=before;
   for(const st of stages){add(role+" preimage "+k,same(id(now),st.before_record));add(role+" exact span "+k,now.slice(st.start_utf16,st.start_utf16+st.before_text.length)===st.before_text);now=now.slice(0,st.start_utf16)+st.after_text+now.slice(st.start_utf16+st.before_text.length);add(role+" stage successor "+k,same(id(now),st.after_record));}
   add(role+" full forward "+k,now===after&&same(id(now),pair.after));
   for(const st of [...stages].reverse())now=now.slice(0,st.start_utf16)+st.before_text+now.slice(st.start_utf16+st.after_text.length);
   add(role+" full inverse "+k,now===before&&same(id(now),pair.before));
   add(role+" exact selected "+k,git(pair.after)===(k===0?git(source.record):git(audit.record)));
  }
  add(role+" no dependency mutation",V.dependency_edits.length===0);
 }
 add("first complete full pair unchanged",First.source_body===source.body&&First.audit_body===audit.body);
 add("first DH15 pending history stays literal",First.dependencies_at_first_pair.dh15.author_index===null&&First.dependencies_at_first_pair.dh15.peer_index===null&&source.body.includes("stronger DH15 author/peer packet was pending"));
 add("later DH15 author joins exact selected source",same(value("dh15_author_review").selected.source,get("dh15_source").record)&&same(value("dh15_author_review").selected.audit,get("dh15_audit").record));
 add("actual donor closed peer retained",git(get("actual_parent_peer_index").record)==="4a695d19a72e5ee518ed398912e04191748fe164");
 add("DH14 closed peer retained",git(get("dh14_peer_index").record)==="828a56f87c5aa280e6bf192efbca1e347fb65bb4");
 add("DH16 closed peer retained",git(get("dh16_peer_index").record)==="7181d0ec4af6a6a5d18e4a92eac7608a99e61f80");
 add("no source edit after first pair",input.selected_source_changes===0);
 add("all current prohibited operations zero",Object.values(input.operations).every(v=>v===0));
 const failed=checks.filter(x=>!x.pass),badBodies=bodies.filter(x=>!x.pass);
 return {schema:"p196-stripstates436-actual-q14-three-successors-source-checks-v1",status:failed.length||badBodies.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY_NATIVE_PENDING",count:checks.length,failed,whole_body_observations:bodies.length,bad_bodies:badBodies,checks,bodies,selected:{source:source.record,audit:audit.record},original_caller_arity:13,full_audit_arity:16,raw_calls:3,raw_operands_each:60,new_helpers:0,copied_helpers:6,public_solver:0,native_invocations:0,old_gate_invocations:0};
}