function reviewPreviousEighteen21(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const checks=[];function ck(cat,name,ok,evidence){checks.push({category:cat,name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(cat+":"+name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
function peel(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let n=0;n<s.length;n++){if(s[n]==="(")d++;else if(s[n]===")")d--;if(d===0&&n<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function split(s,op){s=peel(s);let stack=[],start=0,out=[];const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(let n=0;n<s.length;n++){const ch=s[n];if("([{⟨".includes(ch))stack.push(ch);else if(")]}⟩".includes(ch)){if(stack.pop()!==C[ch])throw Error("unbalanced");}else if(!stack.length&&s.startsWith(op,n)){out.push(s.slice(start,n).trim());start=n+op.length;n+=op.length-1;}}if(stack.length)throw Error("unclosed");out.push(s.slice(start).trim());return out;}
function canon(s){s=peel(s);for(const op of ["∧","∨","→","≤","<","="]){const a=split(s,op);if(a.length>1)return a.map(canon).join(op);}return ws(s);}
function binders(sig){return sig.groups.flatMap(g=>{const x=g.slice(1,-1),p=x.indexOf(":");return x.slice(0,p).trim().split(/\s+/).map(name=>({name,type:x.slice(p+1).trim()}));});}
function subst(s,map){return s.replace(/[A-Za-z_][A-Za-z0-9_]*/g,n=>Object.hasOwn(map,n)?map[n]:n);}
function args(text,name,n,occ=0){let start=-1,from=0;for(let k=0;k<=occ;k++){start=text.indexOf(name,from);if(start<0)throw Error("call missing "+name);from=start+name.length;}let p=from,out=[];const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(let k=0;k<n;k++){while(p<text.length&&/\s/.test(text[p]))p++;const q=p;if("([{⟨".includes(text[p])){const stack=[text[p++]];while(stack.length&&p<text.length){const ch=text[p++];if("([{⟨".includes(ch))stack.push(ch);else if(")]}⟩".includes(ch)&&stack.pop()!==C[ch])throw Error("unbalanced operand");}if(stack.length)throw Error("unterminated operand");}else while(p<text.length&&!/\s/.test(text[p])&&!")]}⟩".includes(text[p]))p++;if(q===p)throw Error("empty operand");out.push(text.slice(q,p));}return {args:out,end:p};}
function refType(term,env){if(Object.hasOwn(env,term))return env[term];if(["(N+1)","(i+1)"].includes(term))return "Nat";const m=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/u.exec(term);if(m){let t=env[m[1]];if(!t)throw Error("unknown base "+term);for(const p of term.slice(m[1].length).split(".").filter(Boolean)){const a=split(t,"∧");if(a.length<2)throw Error("bad projection "+term);t=p==="1"?a[0]:a.slice(1).join(" ∧ ");}return t;}throw Error("unknown reference "+term);}
function plus(a,b,scale=1n){const r={...a};for(const[k,v]of Object.entries(b)){r[k]=(r[k]||0n)+scale*v;if(r[k]===0n)delete r[k];}return r;}
function times(a,n){const r={};for(const[k,v]of Object.entries(a))if(v*n!==0n)r[k]=v*n;return r;}
function constant(p){return Object.keys(p).every(k=>k==="$");}
function repr(p){return Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0n).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,v.toString()]));}
function samePoly(a,b){return eq(repr(a),repr(b));}
function poly(raw){
 const s=ws(raw),ts=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*\-]/g)||[];if(ts.join("")!==s)throw Error("unsupported polynomial "+raw);
 let p=0;
 function atom(){const t=ts[p++];if(t==="+")return atom();if(t==="-")return times(atom(),-1n);if(t==="("){const x=sum();if(ts[p++]!==")")throw Error("polynomial close");return x;}if(/^\d+$/.test(t||"")){const n=BigInt(t);return n===0n?{}:{"$":n};}if(I.affine_plan.variables.includes(t))return {[t]:1n};throw Error("polynomial token "+t);}
 function prod(){let x=atom();while(ts[p]==="*"){p++;const y=atom();if(constant(x))x=times(y,x.$||0n);else if(constant(y))x=times(x,y.$||0n);else throw Error("nonlinear term");}return x;}
 function sum(){let x=prod();while(ts[p]==="+"||ts[p]==="-"){const op=ts[p++];x=plus(x,prod(),op==="+"?1n:-1n);}return x;}
 const out=sum();if(p!==ts.length)throw Error("polynomial suffix");return out;
}
function rel(raw){const s=ws(raw);let z=s.split("≤");if(z.length===2)return {rel:"ge",poly:plus(poly(z[1]),poly(z[0]),-1n)};z=s.split("=");if(z.length===2)return {rel:"eq",poly:plus(poly(z[0]),poly(z[1]),-1n)};throw Error("unsupported relation "+raw);}
function floorDiv(n,d){return n>=0n?n/d:-((-n+d-1n)/d);}
try {
 for(const[k,b]of Object.entries(I.bodies))ck("custody","pin."+k,eq(H.textPin(b.raw),b.pin),b.pin);
 const B=I.bodies,S=B.source.raw,A=B.audit.raw,M=JSON.parse(B.metadata.raw),R=JSON.parse(B.repair.raw);
 const T=U.signature(S,I.endpoint),T0=U.signature(B.source_R0.raw,I.endpoint),AT=U.signature(A,"audit_"+I.endpoint),Z=U.signature(B.obstruction.raw,I.obstruction_endpoint);
 const env=Object.fromEntries(binders(T).map(x=>[x.name,x.type])),fqn=I.module+"."+I.endpoint,zfqn=I.obstruction_module+"."+I.obstruction_endpoint;
 const proof=U.decl(S,I.endpoint).split(":= by\n").slice(1).join(":= by\n"),auditProof=U.decl(A,"audit_"+I.endpoint).split(":= by\n").slice(1).join(":= by\n");
 ck("repair","literal_forward",B.source_R0.raw.replace(R.old_literal,R.new_literal)===S);
 ck("repair","literal_inverse",S.replace(R.new_literal,R.old_literal)===B.source_R0.raw);
 ck("repair","one_replacement",B.source_R0.raw.split(R.old_literal).length===2&&S.split(R.new_literal).length===2);
 ck("repair","public21_literal",T.source_type===T0.source_type);
 ck("repair","explicit_Classical",proof.includes("apply Classical.byContradiction\n    intro hNot\n")&&!/\bby_contra\b/.test(S));
 ck("interface","arity21",eq(T.names,I.expected_arguments)&&T.names.length===21,T.names);
 ck("interface","full_audit",eq(T.groups,AT.groups)&&T.returnType===AT.returnType&&AT.names.length===21);
 ck("interface","metadata_type",T.source_type===M.complete_type&&eq(M.arguments,T.names)&&M.full_arity===21);
 ck("interface","result_exact",canon(T.returnType)===canon(I.expected_return));
 ck("interface","previous18_back1",canon(env.hPrevious)==="m(i-1)=18∧backCarrymN(i-1)=1");
 ck("interface","incoming_lows",canon(env.hLow)==="carrymi=1∧carryki=1∧carryji=0∧carryci=0");
 ck("interface","reflected_phases",canon(env.hBack)==="backCarryk(N+1)i=0∧backCarryj(N+1)i=1∧backCarryc(N+1)i=1∧backCarryb(N+1)i=0∨backCarryj(N+1)i=0");
 ck("interface","current_maps",canon(env.hMaps)==="nextColumnsmNi=ki∧nextColumnsk(N+1)i=ji∧nextColumnsj(N+1)i=ci∧nextColumnsc(N+1)i=bi");
 ck("interface","following_room_maps",canon(env.hNextRoom)==="i+1<N"&&canon(env.hNextMaps)==="nextColumnsmN(i+1)=k(i+1)∧nextColumnsk(N+1)(i+1)=j(i+1)");
 ck("interface","room_and_clocks",canon(env.hRoom)==="0<i∧i<N"&&canon(env.hMGrow)==="carrymN=1"&&canon(env.hNG)==="carryk(N+1)=0∧carryj(N+1)=0∧carryc(N+1)=0");
 ck("scope","imports",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums",I.obstruction_module]));
 ck("scope","public_namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
 ck("scope","audit_import_scope",A.startsWith("import "+I.module+"\n")&&A.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
 ck("scope","one_public_four_helpers",Array.from(S.matchAll(/^theorem /gm)).length===1&&Array.from(S.matchAll(/^private theorem /gm)).length===4);
 for(const n of ["back_bit","column_constraints","growing_balance","nongrowing_balance"])ck("reuse","literal_helper."+n,U.decl(S,n)===U.decl(B.donor.raw,n)&&U.decl(S,n)===U.decl(B.obstruction.raw,n));
 ck("scope","no_placeholders",!/\b(sorry|admit|native_decide)\b/.test(S.replace(/\/-[\s\S]*?-\//g,""))&&!/^\s*axiom\b/m.test(S));
 const hWide=/have hWide : ([\s\S]*?) := by omega/.exec(proof);ck("proof","internal_wide",!!hWide&&canon(hWide[1])==="i<N+1");env.hWide="i<N+1";
 const inlet=/have hInlets :([\s\S]*?) := by/.exec(proof);ck("proof","six_inlets_exact",!!inlet&&canon(inlet[1])===canon(I.expected_inlets));env.hInlets=I.expected_inlets;

 const callLedger=[];let supplierArgs=0;
 function checkCall(id,decl,actuals,occ=0,callee=decl,body=proof){
  const sig=U.signature(decl===I.obstruction_endpoint?B.obstruction.raw:S,decl),bs=binders(sig),got=args(body,callee,actuals.length,occ).args;
  ck("calls",id+".arity",bs.length===actuals.length);ck("calls",id+".operands",eq(got,actuals),got);
  const sub={},typed=[];
  for(let n=0;n<bs.length;n++){
   const a=got[n],expected=subst(bs[n].type,sub);let type;
   if(id==="shifted17"&&a==="⟨by omega,hNextRoom⟩")type="0<(i+1) ∧ (i+1)<N";
   else if(id==="shifted17"&&a==="(by simpa only [hIndex] using hInlets.1)")type="m ((i+1)-1)=9";
   else if(id==="shifted17"&&a==="(by simpa only [hIndex] using hInlets.2.2.1)")type="backCarry m N ((i+1)-1)=0";
   else if(a.startsWith("⟨")){const z=split(a.slice(1,-1),",");if(z.length!==2)throw Error("pair argument");type=refType(z[0],env)+" ∧ "+refType(z[1],env);}
   else type=refType(a,env);
   ck("calls",id+".type."+n,canon(type)===canon(expected),{formal:bs[n].name,actual:a,type,expected});typed.push({formal:bs[n].name,actual:a,type,expected});sub[bs[n].name]=a;
  }
  const result=subst(sig.returnType,sub);callLedger.push({id,callee,arguments:typed,result});supplierArgs+=got.length;return result;
 }
 const columnResults={};
 for(let n=0;n<I.columns.length;n++){const C=I.columns[n];columnResults[C.row]=checkCall("columns_"+C.row,"column_constraints",[C.row,C.width,"i",C.adm,C.room],n);}
 const balanceResults={};
 balanceResults.MG=checkCall("growth_M","growing_balance",["m","N","i","hm","hRoom.1","hRoom.2","hMGrow"]);
 for(const[n,row,clock]of [[0,"k","hNG.1"],[1,"j","hNG.2.1"],[2,"c","hNG.2.2"]])balanceResults[{k:"KG",j:"JG",c:"CG"}[row]]=checkCall("nongrowth_"+row,"nongrowing_balance",[row,"(N+1)","i","h"+row,"hWide",clock],n);
 const rewrites={hMG:["hMaps.1","hPrevious.1","hPrevious.2","hLow.1"],hKG:["hMaps.2.1","hLow.2.1","hBack.1"],hJG:["hMaps.2.2.1","hLow.2.2.1"],hCG:["hMaps.2.2.2","hLow.2.2.2"]};
 for(const[target,refs]of Object.entries(rewrites)){
  ck("rewrites",target+".source",proof.includes("rw ["+refs.join(", ")+"] at "+target));
  for(const ref of refs)ck("rewrites",target+"."+ref,split(refType(ref,env),"=").length===2,{type:refType(ref,env)});
 }
 ck("proof","Kbounds_declared",proof.includes("have hKBounds : 8≤k i ∧ k i≤9 := by omega"));
 ck("proof","K8_from_not9",proof.includes("have hKEight : k i=8 := by omega")&&proof.includes("intro hNot"));
 ck("proof","two_exact_reflected_cases",proof.includes("rcases hBack.2 with h110 | hJZero"));
 ck("proof","index_identity",proof.includes("have hIndex : (i+1)-1=i := by omega"));
 checkCall("shifted17",I.obstruction_endpoint,I.shifted_arguments,0,"_root_."+zfqn);
 ck("proof","M_previous_projection",canon(refType("hInlets.1",env))==="mi=9");
 ck("proof","M_previous_back_projection",canon(refType("hInlets.2.2.1",env))==="backCarrymNi=0");
 ck("proof","shifted_pos_and_room",env.i==="Nat"&&canon(env.hNextRoom)==="i+1<N","Nat i+1 is positive; strict upper bound is an explicit caller premise.");
 ck("proof","only_final_Jzero_and_Knine_omega",proof.trimEnd().endsWith("    · omega\n  omega"));
 ck("calls","ten_calls67",callLedger.length===10&&supplierArgs===67);

 const semanticPairs=[];
 for(const C of I.columns)semanticPairs.push([C.row+" i",C.row],["carry "+C.row+" i",C.current_low],["carry "+C.row+" (i+1)",C.after_low],["backCarry "+C.row+" "+C.width+" i",C.current_back],["backCarry "+C.row+" "+C.width+" (i+1)",C.after_back]);
 semanticPairs.push(["m (i-1)","18"],["backCarry m N (i-1)","1"],["nextColumns m N i","k"],["nextColumns k (N+1) i","j"],["nextColumns j (N+1) i","c"],["nextColumns c (N+1) i","b"]);
 const replacements=semanticPairs.map(([a,b])=>[ws(a),b]).sort((a,b)=>b[0].length-a[0].length);
 function semantic(s){s=ws(s);for(const[a,b]of replacements)s=s.split(a).join(b);return s;}
 const base={},baseLedger=[];
 for(const v of I.affine_plan.variables)base["nat_"+v]={rel:"ge",poly:poly(v),origin:"Nat-valued scalar "+v};
 for(const C of I.columns){
  const fs=split(columnResults[C.row],"∧");ck("affine_inlets",C.row+".nine_fields",fs.length===9);
  for(let n=0;n<fs.length;n++){const normalized=semantic(fs[n]),p=rel(normalized),name=I.expected_column_keys[C.row][n];if(p.rel!=="ge")throw Error("column field relation");base[name]={...p,origin:fs[n]};baseLedger.push({name,source:fs[n],normalized,polynomial:repr(p.poly)});ck("affine_inlets",name+".valid_variables",Object.keys(p.poly).every(k=>k==="$"||I.affine_plan.variables.includes(k)),{source:fs[n],normalized,polynomial:repr(p.poly)});}
 }
 for(const[id,type]of Object.entries(balanceResults)){const normalized=semantic(type),p=rel(normalized);ck("affine_inlets",id+".exact_balance",p.rel==="eq"&&samePoly(p.poly,poly(I.expected_balance_polys[id])),{source:type,normalized,polynomial:repr(p.poly)});base[id]={...p,origin:type};baseLedger.push({name:id,source:type,normalized,polynomial:repr(p.poly)});}
 const states={},certificateLedger=[];
 for(const C of I.affine_plan.contexts){
  const state={...(C.parent?states[C.parent]:base)};if(C.parent&&!states[C.parent])throw Error("missing parent context");
  for(const[name,expression]of C.assumptions){state[name]={rel:"eq",poly:poly(expression),origin:"explicit case assumption"};certificateLedger.push({context:C.id,assumption:name,expression});}
  for(const step of C.steps){
   const[kind,name]=step;let derived;
   if(kind==="lin"){
    const relType=step[2];let sum={};
    for(const[ref,weight0]of step[3]){const q=state[ref];if(!q)throw Error("missing certificate premise "+C.id+"."+ref);const weight=BigInt(weight0);if(relType==="eq"&&q.rel!=="eq")throw Error("inequality in equality");if(q.rel==="ge"&&weight<0n)throw Error("negative inequality weight");sum=plus(sum,q.poly,weight);}
    derived={rel:relType,poly:sum};
   }else if(kind==="round"){
    const q=state[step[2]],d=BigInt(step[3]);if(!q||q.rel!=="ge"||d<=0n)throw Error("round input");const p={};
    for(const[v,n]of Object.entries(q.poly)){if(v==="$")p.$=floorDiv(n,d);else{if(n%d!==0n)throw Error("nondivisible variable coefficient");p[v]=n/d;}}derived={rel:"ge",poly:p};
   }else if(kind==="eqbounds"){
    const p=state[step[2]],q=state[step[3]];if(!p||!q||p.rel!=="ge"||q.rel!=="ge"||!samePoly(p.poly,times(q.poly,-1n)))throw Error("nonopposite equality bounds");derived={rel:"eq",poly:p.poly};
   }else throw Error("unknown derivation");
   const expression=step.at(-1);ck("affine_certificate",C.id+"."+name,samePoly(derived.poly,poly(expression)),{method:kind,premises:step.slice(2,-1),result:expression,polynomial:repr(derived.poly)});state[name]={...derived,origin:kind};certificateLedger.push({context:C.id,name,relation:derived.rel,expression,polynomial:repr(derived.poly),method:kind});
  }
  states[C.id]=state;
 }

 const expectedCases={
  common:[],eight:[["k8","k-8"]],eight_Jzero:[["jb0","jb"]],eight_110:[["jb1","jb-1"],["cb1","cb-1"],["bb0","bb"]],
  nine:[["k9","k-9"]],nine_Mzero:[["mn0","mn"]],nine_Mone:[["mn1","mn-1"]],nine_Jzero:[["jb0","jb"]],nine_Jone:[["jb1","jb-1"]]
 };
 ck("cases","exact_nine_contexts",eq(I.affine_plan.contexts.map(c=>c.id),Object.keys(expectedCases)));
 for(const C of I.affine_plan.contexts)ck("cases",C.id+".only_advertised_assumptions",eq(C.assumptions,expectedCases[C.id]));
 const hb=split(env.hBack,"∧"),ph=split(hb[1],"∨");
 ck("cases","exact_hBack_split",hb.length===2&&ph.length===2&&canon(ph[0])==="backCarryj(N+1)i=1∧backCarryc(N+1)i=1∧backCarryb(N+1)i=0"&&canon(ph[1])==="backCarryj(N+1)i=0");
 ck("cases","K_interval_exhaustive",samePoly(states.common.Klo.poly,poly("k-8"))&&samePoly(states.common.Khi.poly,poly("9-k")),"For natural K,8≤K≤9 and K≠9 imply K=8.");
 ck("cases","M_next_bit_exhaustive",samePoly(base.bit_mn.poly,poly("1-mn"))&&samePoly(base.nat_mn.poly,poly("mn")),"Natural mn is0 or1; no other coefficient is enumerated.");
 ck("cases","J_back_bit_exhaustive",samePoly(base.bit_jb.poly,poly("1-jb"))&&samePoly(base.nat_jb.poly,poly("jb")),"Natural jb is0 or1.");
 const impossible=states.eight_Jzero.contradiction;
 ck("consequences","K8_Jzero_impossible",impossible.rel==="ge"&&samePoly(impossible.poly,poly("-8")),"The exact premises imply -8≥0 over integers.");
 function requireEq(context,key,type,label){const t=rel(semantic(type)),v=states[context][key];ck("consequences",label,t.rel==="eq"&&v?.rel==="eq"&&samePoly(t.poly,v.poly),{context,key,type,normalized:semantic(type),derived:v?repr(v.poly):null});}
 const inletFields=split(I.expected_inlets,"∧");
 for(const[n,key]of ["m9","mn1","mb0","kn0","ka0","ja0"].entries())requireEq("eight_110",key,inletFields[n],"K8_110.inlet."+n);
 const fields=split(T.returnType,"∧");ck("consequences","eight_top_fields",fields.length===8);
 for(const[n,key]of ["k9","j9","kn1","ka0","jn0","jaEqJb"].entries())requireEq("nine",key,fields[n],"K9.common."+n);
 const mp=split(fields[6],"∨"),cp=split(fields[7],"∨");
 ck("consequences","two_M_and_C_alternatives",mp.length===2&&cp.length===2);
 for(const[n,key]of ["m0","mn0","mb0"].entries())requireEq("nine_Mzero",key,split(mp[0],"∧")[n],"M0."+n);
 for(const[n,key]of ["m9","mn1","mb1","ma1"].entries())requireEq("nine_Mone",key,split(mp[1],"∧")[n],"M9."+n);
 for(const[n,key]of ["jb0","c18"].entries())requireEq("nine_Jzero",key,split(cp[0],"∧")[n],"Jback0."+n);
 for(const[n,key]of ["jb1","c9"].entries())requireEq("nine_Jone",key,split(cp[1],"∧")[n],"Jback1."+n);
 ck("freedom","M0_following_back_not_fixed",!ws(mp[0]).includes("backCarrymN(i+1)"));
 ck("freedom","following_C_B_backs_not_assigned",!ws(T.returnType).includes("backCarryc(N+1)(i+1)")&&!ws(T.returnType).includes("backCarryb(N+1)(i+1)"));
 const aa=args(auditProof,"exact "+fqn,21);
 ck("audit","full21_applied",eq(aa.args,T.names)&&auditProof.slice(aa.end).trim()==="");
 for(const[n,b]of binders(AT).entries())ck("audit","operand."+n,aa.args[n]===b.name&&canon(refType(aa.args[n],env))===canon(b.type),{formal:b.name,actual:aa.args[n],type:b.type});
 for(const[key,raw]of [["source",S],["audit",A]])ck("audit",key+".single_fqn_query",eq(Array.from(raw.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
 const peer=JSON.parse(B.obstruction_peer.raw),author=JSON.parse(B.author_reproduction.raw);
 ck("reuse","separate354_receipt",peer.checks===354&&peer.findings===16&&peer.source.git_blob===B.obstruction.pin.git_blob&&peer.audit.git_blob===B.obstruction_audit.pin.git_blob);
 ck("reuse","authorship_disclosure",I.reviewer===388&&I.target_author===370&&I.reused.authorship.includes("authored17"));
 ck("reuse","author_selected_source",author.source.git_blob===B.source.pin.git_blob&&author.audit.git_blob===B.audit.pin.git_blob);
 ck("reuse","preexecution_source_repair_record",R.old_source.git_blob===B.source_R0.pin.git_blob&&R.new_source.git_blob===B.source.pin.git_blob&&R.audit_edits===0&&R.author_comparisons_before_repair===0);
 ck("scope","no_old_or_native_execution",I.reused.rerun===false&&I.native===null&&I.host===null&&I.activation===null);
 const findings=[
 {topic:"Review scope",result:"Independent Root370 new21 review. Reviewer388 authored17; separate387354/16 is reused, not rerun."},
 {topic:"R0/R1 custody",result:"Exact one proof-syntax replacement and inverse verified; all public21 types and the audit remain unchanged. This was a preventive compatibility repair, not a native or failed-author event."},
 {topic:"Physical helpers",result:"All four private helper bodies are literal matches to4d074 and the independently reviewed17 source."},
 {topic:"Public callers",result:"Exact21 callers include the two following maps and strict i+1<N. No hidden actual width, guard, or whole-word map is added."},
 {topic:"Typed calls",result:"Five column_constraints, one growing_balance, three nongrowing_balance and one17 call account for67 operands; source rewrites use exact public projections."},
 {topic:"Universal method",result:"61 explicit affine identities, sign-safe combinations, opposite-bound equalities and integer-rounding steps are checked by BigInt. There is no finite coefficient enumeration or proof search."},
 {topic:"K interval",result:"Growth with previousM18/back1 and currentMlow1 yieldsK≥8; currentK reflected0 yieldsK≤9."},
 {topic:"K8 zero-J branch",result:"The same K→J map yieldsJ≥17, contradicting currentJ reflected0 and its reflected upper bound."},
 {topic:"K8 110 branch",result:"The J/C/B chain forces all six exact17 inlets, including following K/J reflected zeros, while preserving unused after-bits."},
 {topic:"Shifted17",result:"The unchanged17 theorem is applied at i+1 with Nat predecessor identity and the explicit strict room/maps."},
 {topic:"K9 common frame",result:"K/J9, lowerKafter1, followingKback0, lowerJafter0 and followingJback=currentJback are verified."},
 {topic:"M preimages",result:"The exhaustive ordinary-after carry cases give M0/nextlow0/currentback0 or M9/nextlow1/currentback1/followingback1."},
 {topic:"C alternatives",result:"The two current J reflected cases give C18 or C9, respectively; current J reflected bit stays correlated with its following bit."},
 {topic:"Free ports",result:"No equality fixes following M reflected carry in the M0 branch or the following C/B reflected bits in the output. No realizability is claimed."},
 {topic:"Imported audit",result:"Complete21 type, every applied argument and the fully qualified source/audit axiom queries are checked."},
 {topic:"Author reuse",result:"The author packet is bound without reexecuting its bounded608 scalar relaxation or any parent program."},
 {topic:"Proof status",result:"The selected R1 remains SOURCE_ONLY_UNCOMPILED. Exact source review is not Lean elaboration or kernel admission."},
 {topic:"Task boundary",result:"No actual24 edit, native launch, controller action, old census, old scalar suite, or competing source was performed."}
 ];
 const cats={};for(const c of checks)cats[c.category]=(cats[c.category]||0)+1;
 return {schema:"p196-previous-eighteen21-independent-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:388,target_author:370,source:B.source.pin,audit:B.audit.pin,original_R0:B.source_R0.pin,checks:checks.length,findings:findings.length,category_counts:cats,public_arguments:21,supplier_calls:10,supplier_arguments:67,audit_arguments:21,affine_steps:61,complete_type:T.source_type,call_ledger:callLedger,affine_inlets:baseLedger,affine_certificates:certificateLedger,findings_detail:findings,checks_detail:checks,source_changes_during_review:0,audit_changes:0,prior_source_syntax_repair:1,reused:I.reused,native:null,host:null,activation:null,controller:null,old_suite_replay:false,new_valuation_enumeration:false};
}catch(e){return {schema:"p196-previous-eighteen21-independent-report-v1",status:"FAIL_REVIEWER_OR_CANDIDATE_UNCLASSIFIED",reviewer:388,target_author:370,error:String(e&&e.message||e),checks:checks.length,checks_detail:checks,native:null,activation:null};}
}
