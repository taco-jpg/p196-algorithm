function checkActualBSixteenElevenGuardSource(I,U){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
 const identity=b=>U.rawIdentity(U.utf8Encode(b,16777216));
 const recordEq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 for(const [git,w] of Object.entries(I.pool))ck("whole body "+git,git===w.record.computed_git_blob&&recordEq(identity(w.body),w.record));
 ck("whole body count",Object.keys(I.pool).length===I.whole_body_count);
 const body=role=>I.pool[I.roles[role]].body;
 const D=Function("return ("+body("declaration_parser")+")")();
 const S=body("source"),A=body("audit"),T=body("template_source"),R=body("raw_source");
 const d=D(S,I.endpoint),td=D(T,I.template_endpoint),rd=D(R,I.raw_endpoint);
 const M=JSON.parse(body("operand_map")),oldM=JSON.parse(body("template_operand_map"));
 const strip=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let depth=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;};
 const top=(s,op)=>{s=strip(s);let depth=0,out=[],p=0;for(let k=0;k<s.length;k++){if("([{⟨".includes(s[k]))depth++;else if(")]}⟩".includes(s[k]))depth--;else if(depth===0&&s[k]===op){out.push(s.slice(p,k).trim());p=k+1;}}out.push(s.slice(p).trim());return out;};
 const terms=s=>{let out=[],depth=0,p=0;for(let k=0;k<s.length;k++){if("([{⟨".includes(s[k]))depth++;else if(")]}⟩".includes(s[k]))depth--;else if(depth===0&&/\s/.test(s[k])){const v=s.slice(p,k).trim();if(v)out.push(v);p=k+1;}}const v=s.slice(p).trim();if(v)out.push(v);return out;};
 ck("seven literal named parameters",eq(d.args,["t","W","f","ht","hf","hRoom","hPrefix"]));
 ck("unchanged explicit header",d.header===td.header);
 const lp=d.result.indexOf("let ff :="),tlp=td.result.indexOf("let ff :=");
 ck("six literal original returned inputs",d.result.slice(0,lp)===td.result.slice(0,tlp)&&(d.result.slice(0,lp).match(/→/g)||[]).length===6);
 const branch="q 11=11 → d 13=16 → q 13=11 →",oldBranch="q 11=11 → d 13=16 → q 13=10 →",bp=d.result.indexOf(branch),tbp=td.result.indexOf(oldBranch);
 ck("unchanged SAME let frame",bp>0&&tbp>0&&d.result.slice(lp,bp)===td.result.slice(tlp,tbp));
 ck("three returned conditional inlets",bp>0&&M.conditional_conclusion_inputs===3);
 ck("literal full public type",d.type===M.full_public_type);
 ck("original13 and full16 accounting",M.original_actual_arity===13&&M.named_parameters===7&&M.original_returned_arrows===6&&M.full_application_arity===16);
 ck("raw60 literal interface",rd.args.length===60&&rd.header===M.raw_public_header&&rd.result===M.raw_conclusion&&M.raw_operands.length===60);
 const instantiated=rd.result.replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\bi\b/g,"10");
 ck("literal whole raw instantiation",instantiated===M.instantiated_raw_conclusion);
 const joint=top(d.result.slice(bp+branch.length),"∧");
 ck("whole raw result retained",joint.length===2&&strip(joint[0])===strip(instantiated));
 ck("exact additional guard result",joint.length===2&&strip(joint[1])===strip(M.new_inference.complete_guarded_conclusion));
 const helpers=[...S.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 ck("six copied helpers only",eq(helpers,M.copied_helpers.map(x=>x.name))&&helpers.length===6);
 for(const h of M.copied_helpers){const n=D(S,h.name),o=D(T,h.name);ck("literal helper "+h.name,S.includes(h.body)&&T.includes(h.body)&&n.type===o.type&&n.proof===o.proof);}
 ck("one public theorem",([...S.matchAll(/^theorem /gm)]).length===1);
 ck("literal common actual frame",d.proof.slice(0,d.proof.indexOf("  intro hQEleven")).trim()===M.copied_frame.body.trim()&&td.proof.includes(M.copied_frame.body.trim()));
 ck("carryS12 before residue12",d.proof.indexOf("have hSLow12")<d.proof.indexOf("have hNextResidue")&&d.proof.includes("(by simpa only [hSLow12] using hGuards 12 hGuardRoom12)"));
 const callee=M.raw_callee,cs=d.proof.indexOf(callee),ce=d.proof.indexOf("  rcases scalar_actual_guards_fourteen_fifteen",cs),operands=terms(d.proof.slice(cs+callee.length,ce).trim());
 ck("single raw Q11 call",cs>=0&&ce>cs&&S.split(callee).length-1===1&&operands.length===60);
 for(let j=0;j<60;j++){
  ck("raw operand "+(j+1),M.raw_operands[j].formal===rd.args[j]&&M.raw_operands[j].position===j+1&&ws(operands[j]||"")===ws(M.raw_operands[j].operand));
  ck("template operand "+(j+1),j===59?M.raw_operands[j].operand==="hQAtT"&&oldM.raw_operands[j].operand==="hQTen":M.raw_operands[j].operand===oldM.raw_operands[j].operand);
 }
 const cut=(p,a,b)=>p.slice(p.indexOf(a),p.indexOf(b,p.indexOf(a)));
 ck("literal guard13",cut(d.proof,"  rcases scalar_actual_guard_thirteen","  have hResult")===cut(td.proof,"  rcases scalar_actual_guard_thirteen","  have hResult"));
 ck("literal guard14",cut(d.proof,"  rcases scalar_actual_guards_fourteen_fifteen","  have hProjection")===cut(td.proof,"  rcases scalar_actual_guards_fourteen_fifteen","  have hProjection"));
 const rawParts=top(rd.result,"∧"),profiles=top(rawParts[6]||"","∨");
 ck("raw eight-conjunct result",rawParts.length===8);
 ck("two complete profiles",profiles.length===2);
 const first=["d (i+4)=7","d (i+4)=8"],cases=["q (i+4)=2 ∨ q (i+4)=3 ∨ q (i+4)=4 ∨ q (i+4)=7 ∨ q (i+4)=8","q (i+4)=11 ∨ q (i+4)=12 ∨ q (i+4)=13 ∨ q (i+4)=16"];
 for(let j=0;j<2;j++){
  const p=top(profiles[j]||"","∧"),g=top(p[14]||"","→");
  ck("profile "+j+" fifteen exact fields",p.length===15&&ws(p[0]||"")===ws(first[j]));
  ck("profile "+j+" conditional cases",g.length===2&&ws(g[1]||"")===ws(cases[j]));
  ck("profile "+j+" SAME guard",g.length===2&&ws(g[0].replace(/\bL\b/g,"W").replace(/\bi\b/g,"10"))===ws("_root_.Direct196Nongrowth.DoubleLowGuard (s (10+4)) (carry s (10+4)+backCarry s (W+4) (10+5)) (carry v (10+4)+backCarry v (W+4) (10+5))"));
 }
 ck("eight-field projection",d.proof.includes("⟨_hWhole,_hT,_hLow,_hBack,_hDNext,_hNo111,hProfiles,_hSMap⟩"));
 ck("two fifteen-field projections",(d.proof.match(/⟨hD,_hE,_hA,_hF,_hU,_hR,_hQ,_hQL,_hQU,_hLQ,_hBQ,_hS,_hSL,_hSU,hGuard⟩/g)||[]).length===2);
 ck("both guard applications",d.proof.includes("exact Or.inl ⟨hD,hGuard hGuard14⟩")&&d.proof.includes("exact Or.inr ⟨hD,hGuard hGuard14⟩"));
 ck("whole result paired with new condition",d.proof.endsWith("exact ⟨hResult,hGuarded⟩"));
 ck("no public solver/admitted term",!/\b(omega|sorry|admit|axiom|native_decide)\b/.test(d.proof));
 ck("literal options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>S.includes("set_option "+x)&&A.includes("set_option "+x)));
 const at=A.slice(A.indexOf("example")+7,A.indexOf(":= by",A.indexOf("example"))).trim();
 ck("complete full audit type",at===d.type);
 const qualified=I.module+"."+I.endpoint,as=A.indexOf("  exact "+qualified),ae=A.indexOf("\n#print",as);
 ck("exact new audit import",A.startsWith("import "+I.module+"\n"));
 ck("full16 audit call",eq(terms(A.slice(as+("  exact "+qualified).length,ae).trim()),["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hQEleven","hDSixteen","hQAtT"]));
 ck("full audit introductions",A.includes("  intro hPal hF7 hF8 hF9 hF10 hF11\n  dsimp only\n  intro hQEleven hDSixteen hQAtT\n"));
 ck("both axiom-query names",S.includes("#print axioms "+qualified)&&A.includes("#print axioms "+qualified));
 ck("exact imports",S.startsWith(T.slice(0,T.indexOf("\n\n")).replace("ThreeGrowingZeroFollowingBSixteenTenNext","ThreeGrowingZeroFollowingBSixteenElevenNext")));
 ck("new raw selection",I.selected_context.ThreeGrowingZeroFollowingBSixteenElevenNext===I.roles.raw_source&&!Object.hasOwn(I.selected_context,"ThreeGrowingZeroFollowingBSixteenTenNext"));
 for(const [name,git]of Object.entries(I.selected_context))ck("complete selected "+name,!!I.pool[git]&&I.pool[git].body.includes(name));
 const rp=JSON.parse(body("raw_peer_review")),tp=JSON.parse(body("template_peer_review"));
 ck("closed raw125 peer reused",rp.comparison_count===125&&rp.status==="PASS_SOURCE_INTERFACE_ONLY_NATIVE_PENDING"&&body("raw_peer_review").includes(I.roles.raw_source));
 ck("closed template54 peer reused",tp.effective_completed_source_comparisons===54&&tp.status==="PASS_INDEPENDENT_SOURCE54_RECOVERED_NATIVE_UNRUN"&&body("template_peer_review").includes(I.roles.template_source));
 for(const role of ["source_inverse","donor_inverse"]){
  const inv=JSON.parse(body(role));let stages=0,positions=0;
  for(const [git,w]of Object.entries(inv.pool))ck(role+" whole body "+git,git===w.record.computed_git_blob&&recordEq(identity(w.body),w.record));
  for(const p of inv.pairs){
   let current=inv.pool[p.before.computed_git_blob].body;
   for(const s of p.stages){
    stages++;positions+=s.spans.length;const b=inv.pool[s.before.computed_git_blob].body,a=inv.pool[s.after.computed_git_blob].body;let f="",r="",bi=0,ai=0,valid=true;
    for(const x of s.spans){valid=valid&&x.before_offset>=bi&&x.after_offset>=ai&&b.slice(x.before_offset,x.before_offset+x.before.length)===x.before&&a.slice(x.after_offset,x.after_offset+x.after.length)===x.after&&U.utf8Encode(b.slice(0,x.before_offset),16777216).length===x.before_byte_offset&&U.utf8Encode(a.slice(0,x.after_offset),16777216).length===x.after_byte_offset;f+=b.slice(bi,x.before_offset)+x.after;r+=a.slice(ai,x.after_offset)+x.before;bi=x.before_offset+x.before.length;ai=x.after_offset+x.after.length;}
    f+=b.slice(bi);r+=a.slice(ai);ck(role+" "+p.role+" reversible stage",valid&&current===b&&f===a&&r===b);current=a;
   }
   ck(role+" "+p.role+" selected endpoint",current===inv.pool[p.after.computed_git_blob].body);
  }
  ck(role+" count agreement",inv.pair_count===2&&stages===inv.stage_count&&positions===inv.position_count&&Object.keys(inv.pool).length===inv.whole_body_count);
 }
 ck("creation2/2/2",JSON.parse(body("source_inverse")).position_count===2);
 ck("donor2/2/24",JSON.parse(body("donor_inverse")).position_count===24);
 ck("twelve concrete manual topics",I.manual_topics.length===12&&I.manual_topics.every(x=>x.statement&&x.source_roles.length));
 ck("scope claimed before source",I.scope.claim_event===13304&&I.scope.task==="p196-r179-actual13-d16-q13-eleven-attachment");
 ck("all runtime slots NULL and old gates0",Object.values(I.operations).every(x=>x===0)&&I.current_execution===null&&I.native_result===null&&I.object===null&&I.observed_axioms===null);
 return {schema:"p196-actual13-b-sixteen-eleven-guard-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"SOURCE_COMPARISON_FAILURE",selected:I.selected,checks,failed:checks.filter(x=>!x.pass),whole_body_count:I.whole_body_count,original_actual_arity:13,conditional_conclusion_inputs:3,audit_application_arity:16,raw_arity:60,new_helpers:0,public_solver:0,native_result:null,observed_axioms:null,object:null,check_count:checks.length};
}
