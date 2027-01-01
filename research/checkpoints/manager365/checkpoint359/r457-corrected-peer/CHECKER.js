return function(B,M){
"use strict";
const S=p=>{if(typeof B[p]!=="string")throw Error("Missing exact body "+p);return B[p];},J=p=>JSON.parse(S(p));
const H=Function(S("58836c0d968a29d2422532fc3d87d75da94588c2"))(),Z=J("1ec2fae739b73decb109f9881a90dce657ecb645");
const R=Function(Z.R+";return {maskLeanPreservingLength};")(),E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return {apiDecl,binderArgs};")(),P=Function(S("ee957a31dab15c6531688033c4309525b19ccf26"))();
const checks=[],short=x=>{const s=JSON.stringify(x);return s&&s.length>400?{serialized_identity:H.ident(s)}:x;},eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:short(a),expected:short(b)})});},ok=(id,p)=>checks.push({id,pass:!!p});
const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
function outer(s){s=norm(s);while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function has(id,s,t){ok(id,norm(s).includes(norm(t)));}
function ordered(id,s,tokens){let p=-1;tokens.forEach((t,n)=>{const q=s.indexOf(t,p+1);ok(id+"."+n,q>p);p=q;});}
for(const rec of M.inputs)eq("input."+rec.identity.git_blob,H.ident(S(rec.identity.git_blob)),rec.identity);
eq("inputs.unique",new Set(M.inputs.map(x=>x.identity.git_blob)).size,M.inputs.length);
const source=S(M.selection.source),api=J(M.selection.api),parent=J("5fcb1097e173261a5b825acea5a92e9a17cdcedc");
const all=[...api.declarations,...api.used_contracts],own=Object.fromEntries(api.declarations.map(d=>[d.name,d])),key=d=>d.owner+"|"+d.qualified,owners=[...new Set(all.map(d=>d.owner))];
eq("api.counts",[api.declarations.length,api.used_contracts.length,all.length,owners.length],[12,254,266,59]);
eq("api.unique",new Set(all.map(key)).size,266);
eq("api.parent_literal",api.used_contracts,[...parent.used_contracts,...parent.declarations]);
for(const owner of owners)eq("mask.length."+owner,R.maskLeanPreservingLength(S(owner)).length,S(owner).length);
for(let n=0;n<all.length;n++){
 const d=all[n],x=E.apiDecl(S(d.owner),d.name,d.owner,d.kind);
 for(const f of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("api."+n+"."+f,["body","declaration"].includes(f)?clean(x[f]):x[f],["body","declaration"].includes(f)?clean(d[f]):d[f]);
 eq("api."+n+".literal",S(d.owner).slice(d.offset,d.offset+d.declaration.length),d.declaration);
}
eq("source.import",source.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight"]);
eq("source.options",source.match(/^set_option [^\n]+/gm),["set_option autoImplicit false","set_option Elab.async false"]);
eq("source.declarations",[...R.maskLeanPreservingLength(source).matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]),api.declarations.map(d=>d.name));
eq("source.arities",api.declarations.map(d=>d.arity),[6,6,8,7,7,18,21,23,19,23,16,17]);
ok("source.no_escape",!/\b(?:sorry|admit|axiom|by_contra|native_decide|unsafe|Mathlib|implemented_by|fin_cases|interval_cases)\b|\bNat\.find\b/.test(R.maskLeanPreservingLength(source)));
ok("source.no_r9_cast",!/\bEarlierQOneActualPorts\b/.test(R.maskLeanPreservingLength(source)));
eq("api.source_identity",api.source,H.ident(source));
eq("api.public_identity",api.public,H.ident(S("06b97fad4a40df47763fd6472f10ab0e5cd8cb68")));
eq("api.full_identity",api.full,H.ident(S("b9b727b67f4d1bac858d5058c78fe0377d1446d8")));
const pub=P.blocks(S("06b97fad4a40df47763fd6472f10ab0e5cd8cb68")),full=P.blocks(S("b9b727b67f4d1bac858d5058c78fe0377d1446d8")),oldFull=P.blocks(S("24daa23e0ada540f5c93451414f92bbb1751f95a")),publicOwn=api.declarations.filter(d=>!d.header.startsWith("private "));
function counts(bs){const ps=bs.map(b=>norm(b.proof)),t=ps.filter(x=>x==="exact rfl"||x==="exact Iff.rfl").length,r=ps.filter(x=>x.startsWith("funext")&&/\bcases\b[\s\S]*rfl/.test(x)).length,c=ps.filter(x=>x.startsWith("constructor ")).length;return[bs.length,bs.reduce((v,b)=>v+b.args.length,0),t+r+c,t,r,c];}
eq("audit.public_counts",counts(pub),[6,119,2,2,0,0]);
eq("audit.full_counts",counts(full),[572,6195,332,326,5,1]);
eq("audit.parent_counts",counts(oldFull),[566,6076,330,324,5,1]);
eq("audit.queries",full.map(b=>b.query),[...S("b9b727b67f4d1bac858d5058c78fe0377d1446d8").matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]));
eq("audit.unique_queries",new Set(full.map(b=>b.query)).size,572);
eq("audit.parent_plus_public",full.map(b=>b.query),[...oldFull,...pub].map(b=>b.query));
for(let n=0;n<oldFull.length;n++)eq("audit.parent_literal."+n,full[n].block,oldFull[n].block);
function audit(d,b,label){
 ok(label+".present",!!b);if(!b)return;
 eq(label+".args",b.args,d.args);eq(label+".binders",norm(b.binders),norm(d.binders));ok(label+".namespace_visible",b.opens.includes(d.namespace));
 if(d.qualified==="DecimalDigits.carry"){eq(label+".body",norm(b.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");eq(label+".proof",norm(b.proof),"funext n cases n <;> rfl");}
 else if(d.kind==="theorem"){eq(label+".type",outer(b.type),outer(d.type));eq(label+".application",norm(b.proof).replace(/^exact @/,"exact "),norm("exact "+d.qualified+" "+d.args.join(" ")));}
 else{const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(label+".operator",at>=0);eq(label+".lhs",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));eq(label+".body",outer(b.type.slice(at+op.length)),outer(d.body));eq(label+".proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}
}
for(let n=0;n<pub.length;n++){eq("audit.new_literal."+n,full[oldFull.length+n].block,pub[n].block);audit(publicOwn[n],pub[n],"audit.public."+n);audit(publicOwn[n],full[oldFull.length+n],"audit.own_full."+n);}
const fullMap=new Map(full.map(b=>[b.query,b]));
api.used_contracts.forEach((d,n)=>{if(!d.header.startsWith("private "))audit(d,fullMap.get(d.qualified),"audit.imported."+n);});
ok("audit.carry_owner",!/\bFoldedDecimal\.carry\b/.test(S("b9b727b67f4d1bac858d5058c78fe0377d1446d8")));
const authorManifest=J("da7255039f6fc1c61342f8d3ef675de1d313cbb8"),I=Object.fromEntries(authorManifest.inputs.map(x=>[x.role,S(x.identity.git_blob)]));
const generated=Function(S("8f165630c9e1b67abf7ec02ebcff6469d7e0d817"))()(I);
eq("generator.public",generated.public,S("06b97fad4a40df47763fd6472f10ab0e5cd8cb68"));
eq("generator.full",generated.full,S("b9b727b67f4d1bac858d5058c78fe0377d1446d8"));

const inv=J("91c55b44afd535f17f8c88b63c8476212e6c4042"),partial=S(inv.source.before.git_blob);
function replaceUnique(s,a,b,label){const p=s.indexOf(a);eq(label+".unique",a.length>0&&p>=0&&s.lastIndexOf(a)===p,true);return p<0?s:s.slice(0,p)+b+s.slice(p+a.length);}
function sourceOps(s,reverse){for(const [n,op] of (reverse?[...inv.source.operations].reverse():inv.source.operations).entries()){const label="inverse.source."+(reverse?"reverse":"forward")+"."+n;if(op.op==="replace_once")s=replaceUnique(s,reverse?op.after:op.before,reverse?op.before:op.after,label);else if(op.op==="insert_before")s=reverse?replaceUnique(s,op.text,"",label):replaceUnique(s,op.marker,op.text+op.marker,label);else throw Error("Unknown source inverse operation");}return s;}
eq("inverse.source.before_identity",H.ident(partial),inv.source.before);eq("inverse.source.after_identity",H.ident(S("2399fbaa88dc6e6bb545b005a3d26d071159fc1b")),inv.source.after);
eq("inverse.source.forward",sourceOps(partial,false),S("2399fbaa88dc6e6bb545b005a3d26d071159fc1b"));eq("inverse.source.reverse",sourceOps(S("2399fbaa88dc6e6bb545b005a3d26d071159fc1b"),true),partial);eq("inverse.source.span_count",inv.source.operations.length,3);
for(const n of [...R.maskLeanPreservingLength(partial).matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]))eq("partial.literal."+n,clean(E.apiDecl(partial,n,inv.source.before.git_blob).declaration),clean(own[n].declaration));
const [imp,tail]=inv.full_audit.operations,oldAudit=S(inv.full_audit.before.git_blob),newAudit=S(inv.full_audit.after.git_blob);
eq("inverse.audit.initial",oldAudit.slice(0,imp.before.length),imp.before);eq("inverse.audit.forward",imp.after+oldAudit.slice(imp.before.length)+tail.text,newAudit);eq("inverse.audit.tail",newAudit.slice(-tail.text.length),tail.text);eq("inverse.audit.reverse",imp.before+newAudit.slice(imp.after.length,-tail.text.length),oldAudit);
const fw=JSON.parse(S(inv.api.before.git_blob)),rv=JSON.parse(S(inv.api.after.git_blob));
for(const [n,op] of inv.api.operations.entries()){
 const label="inverse.api.forward."+n;
 if(op.op==="delete"){eq(label+".old",fw[op.key],op.old);delete fw[op.key];}
 else if(op.op==="add"){eq(label+".absent",Object.hasOwn(fw,op.key),false);fw[op.key]=op.value;}
 else if(op.op==="replace"){eq(label+".old",fw[op.key],op.old);fw[op.key]=op.value;}
 else if(op.op==="append_array"){eq(label+".old_length",fw[op.key].length,op.old_length);fw[op.key].push(...op.items);}
 else throw Error("Unknown API forward operation");
}
for(const [n,op] of [...inv.api.operations].reverse().entries()){
 const label="inverse.api.reverse."+n;
 if(op.op==="add"){eq(label+".value",rv[op.key],op.value);delete rv[op.key];}
 else if(op.op==="delete"){eq(label+".absent",Object.hasOwn(rv,op.key),false);rv[op.key]=op.old;}
 else if(op.op==="replace"){eq(label+".value",rv[op.key],op.value);rv[op.key]=op.old;}
 else if(op.op==="append_array"){eq(label+".items",rv[op.key].slice(op.old_length),op.items);rv[op.key].splice(op.old_length);}
}
const serial=(o,keys)=>JSON.stringify(Object.fromEntries(keys.map(k=>[k,o[k]])),null,2)+"\n";
eq("inverse.api.forward",serial(fw,inv.api.after_key_order),S(inv.api.after.git_blob));eq("inverse.api.reverse",serial(rv,inv.api.before_key_order),S(inv.api.before.git_blob));
eq("copied.count",api.copied_private.length,6);
api.copied_private.forEach((d,n)=>{eq("copied."+n+".selected",own[d.name].declaration,d.declaration);eq("copied."+n+".donor",clean(E.apiDecl(S(d.owner),d.name,d.owner).declaration),d.declaration);eq("copied."+n+".claim",d.same_literal,true);});

const ep=own.seventeen_high_eighteen_prior_eight_band,epOld=parent.declarations.find(d=>d.name==="seventeen_high_eighteen_outer_fourteen_prior_eight"),data=own.SeventeenHighEighteenPriorEightBandData,band=own.EighteenPriorEightEarlierAt,roomProof=own.actual_prior_eight_intrinsic_room,notOne=own.actual_prior_eight_not_one,joinProof=own.actual_prior_eight_earlier_band;
eq("original17.binders",ep.binders,epOld.binders);eq("original17.args",ep.args,epOld.args);eq("original17.arity",ep.arity,17);
eq("original17.full_parent_first",ep.type,"("+epOld.type+") ∧\n    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f");
eq("original17.parent_call_once",(ep.body.match(/have retained := seventeen_high_eighteen_outer_fourteen_prior_eight/g)||[]).length,1);
ordered("original17.order",ep.body,["refine ⟨retained, ?_⟩","intro k hk exited before i data","intro count positive bounded walk eighteen","supplied.2 count positive bounded walk eighteen","intro regularNine uOutZero vOutOne nextVFourteen kappa","intro bHigh aFirst bFirst aLast cLow","have prior := priorSupply bHigh aFirst bFirst aLast cLow","intro eightValue","have outer := prior.2 eightValue","have ten := actual_prior_eight_intrinsic_room","have bands :","before (n - 3)","exact actual_prior_eight_earlier_band"]);
const supply=J("6f3684a22997b50f94b136dc55cb73515bb0e9e8");
eq("supply.binders",supply.original17.binders,ep.binders);eq("supply.args",supply.original17.arguments,ep.args);eq("supply.parent",supply.original17.whole_parent_type,epOld.type);eq("supply.no_new_arguments",supply.original17.new_arguments,0);eq("supply.quantified_body",supply.quantified_endpoint.complete_body,data.body);eq("supply.state_body",supply.complete_new_state,band.body);
eq("supply.terminal_five",supply.guards.terminal_five,["q (s + 1) = 9","carry u (s + 1) = 0","carry v (s + 1) = 1","v (s + 1) = 14","carry r (s + 1) = 1"]);
eq("supply.outer_five",supply.guards.outer_five,["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0"]);eq("supply.Q8",supply.guards.selected_conditional,"q (s - 5) = 8");
ordered("room.F_boundary",roomProof.body,["modes, deepF, _deepBack, priorF, _le","_fHead, _fOne, _fTwo, fThree","have farE","by_cases atEight : s = 8","rw [index, fThree] at priorF","by_cases atNine : s = 9","rw [index, fThree] at deepF"]);
ordered("H1.actual_cells",notOne.body,["have nextHC","have nextPC","have hc","have pc","have currentP","have currentHLow","have currentHBack","have currentPLow","have currentPBack","have ph","have pp","have previousH","have qc","have qp","have older := folded_carry_transition q W (s - 8)","have actualOlderBack := older.2","rcases modes with one | tenValue"]);
for(const [n,t] of ["s - 6 + 1 = s - 5","s - 7 + 1 = s - 6","s - 8 + 1 = s - 7","s - 6 - 1 = s - 7","s - 7 - 1 = s - 8","W - 1 - (s - 8) = W - (s - 7)","rw [olderNext, olderBack] at older","have previousH : h (s - 7) = 12"].entries())has("H1.indices."+n,notOne.body,t);
eq("H1.both_modes",(notOne.body.match(/qOut, qInner⟩\n    omega/g)||[]).length,2);
ordered("state.order",joinProof.body,["have notOne","have savedModes","have cells := physical_cells","have nextHC","have nextPC","have hc","have pc","have hModes","have qValues","have qLow","have qBack","refine ⟨old, ten, currentBand, previousBand, cells, notOne","have state : H4NineAt","have flat : FlatNineAt","intro qTen","uLow, uBack, vLow, vBack, qOut, qInner"]);
for(const [n,t] of ["q (s - 6) = 1 ∨ q (s - 6) = 10","refine ⟨currentBand, cells, four, pNine, qValues, qLow, qBack","flat, currentBand, uLow, vLow, uBack, vBack, uTwelve, vFive, qTen","simpa only [currentNext] using farULow","simpa only [currentNext] using farUBack","simpa only [currentNext] using farVLow","simpa only [currentNext] using farVBack","simpa only [currentNext] using qOut"].entries())has("state.actual_ports."+n,joinProof.body,t);
const find=n=>{const ds=all.filter(d=>d.name===n);if(ds.length!==1)throw Error("Contract "+n+" count "+ds.length);return ds[0];};
eq("projection.Growing_first",norm(find("GrowingCoupledNineAt").body.split("∧")[0]),"CoupledNineAt P h p g i");
eq("projection.Coupled_first",norm(find("CoupledNineAt").body.split("∧")[0]),"NineBandAt P g i");
eq("projection.Flat_third",norm(find("FlatNineAt").body.split("∧")[2]),"NineBandAt P g i");
const flatArg=joinProof.body.match(/refine ⟨nine, pNine, ([^,]+), \?_, \?_, \?_, \?_⟩/);
ok("projection.constructor_found",!!flatArg);eq("projection.required_NineBand_field",flatArg&&flatArg[1],"currentBand.1.1");

const consumers=J("61d9aa054fd7ecbb114431646d5cfe9020414212");eq("consumers.count",consumers.contracts.length,2);
for(const [n,c] of consumers.contracts.entries()){const x=E.apiDecl(S(c.source.git_blob),c.name,c.source.git_blob);for(const f of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("reference."+n+"."+f,["body","declaration"].includes(f)?clean(x[f]):x[f],["body","declaration"].includes(f)?clean(c.contract[f]):c.contract[f]);eq("reference."+n+".identity",H.ident(S(c.source.git_blob)),c.source);ok("reference."+n+".not_called",!new RegExp("\\b"+c.name+"\\b").test(R.maskLeanPreservingLength(source)));}
eq("reference.OneTen_definition",consumers.one_ten_definition,find("OneTenPhaseAt"));eq("reference.H4_definition",consumers.h4_definition,find("H4NineAt"));ok("reference.private_H4",consumers.contracts[0].contract.header.startsWith("private theorem "));ok("reference.OneTen_public",consumers.contracts[1].contract.header.startsWith("theorem "));
for(const [n,path] of M.import_paths.entries()){const route=[M.selection.source,...path.slice(1)];for(let j=0;j+1<route.length;j++){const ns=S(route[j+1]).match(/^namespace (Direct196Nongrowth\.\S+)/m)[1];ok("bounded_import_path."+n+"."+j,[...S(route[j]).matchAll(/^import (\S+)/gm)].some(m=>m[1]==="P196."+ns));}}
const repair=J("4c794b611e8f2b14e64c0c06d4ac23d3bbd23d84"),originalSource=S(repair.source.before.git_blob),repairedSource=S(repair.source.after.git_blob),originalAPI=J(repair.api.before.git_blob),repairedAPI=J(repair.api.after.git_blob),span=repair.source.spans[0];
eq("repair.one_span",repair.source.spans.length,1);eq("repair.before_identity",H.ident(originalSource),repair.source.before);eq("repair.after_identity",H.ident(repairedSource),repair.source.after);
eq("repair.forward",replaceUnique(originalSource,span.before,span.after,"repair.forward_span"),repairedSource);
eq("repair.reverse",replaceUnique(repairedSource,span.after,span.before,"repair.reverse_span"),originalSource);
eq("repair.API.changed_paths",repair.api.changed_paths,["source","declarations"]);
for(const k of Object.keys(originalAPI))if(!repair.api.changed_paths.includes(k))eq("repair.API.unchanged."+k,repairedAPI[k],originalAPI[k]);
eq("repair.API.old_source",repair.api.old_source,originalAPI.source);eq("repair.API.new_source",repair.api.new_source,repairedAPI.source);eq("repair.API.old_declarations",repair.api.old_declarations,originalAPI.declarations);eq("repair.API.new_declarations",repair.api.new_declarations,repairedAPI.declarations);
const forwardAPI={...originalAPI,source:repair.api.new_source,declarations:repair.api.new_declarations},reverseAPI={...repairedAPI,source:repair.api.old_source,declarations:repair.api.old_declarations};
eq("repair.API.forward",JSON.stringify(forwardAPI,null,2)+"\n",S(repair.api.after.git_blob));eq("repair.API.reverse",JSON.stringify(reverseAPI,null,2)+"\n",S(repair.api.before.git_blob));
for(let n=0;n<originalAPI.declarations.length;n++){const x=originalAPI.declarations[n],y=repairedAPI.declarations[n];for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","opens"])eq("repair.decl."+n+"."+k,y[k],x[k]);if(x.name==="actual_prior_eight_earlier_band"){eq("repair.proof.body",y.body,replaceUnique(x.body,span.before,span.after,"repair.proof_body_span"));eq("repair.proof.declaration",y.declaration,replaceUnique(x.declaration,span.before,span.after,"repair.proof_decl_span"));}else{eq("repair.untouched."+n+".body",y.body,x.body);eq("repair.untouched."+n+".decl",y.declaration,x.declaration);}}
eq("repair.public_literal",repair.unchanged.public,H.ident(S("06b97fad4a40df47763fd6472f10ab0e5cd8cb68")));eq("repair.full_literal",repair.unchanged.full,H.ident(S("b9b727b67f4d1bac858d5058c78fe0377d1446d8")));
const finding=J("6575f3fd7bb34f74ac6523222b4b0d0c39e19eb8");eq("finding.before",finding.span.before.trim(),span.before);eq("finding.after",finding.span.proposed_after.trim(),span.after);eq("finding.original_identity",finding.source,H.ident(originalSource));
const repro=J("652bd4d4b704458d17d4677273d9a1132755dafa"),authorReport=J("6960e8a20fcf6b23cda48df8db3aa17f7756e333");
eq("author.repro.byte_exact",repro.byte_exact,true);eq("author.repro.report",repro.actual_report,H.ident(S("6960e8a20fcf6b23cda48df8db3aa17f7756e333")));eq("author.repro.counts",repro.counts,authorReport.counts);eq("author.report_counts",[authorReport.counts.checks,authorReport.counts.passed,authorReport.counts.failed],[6096,6096,0]);
const author=J("59f24925bfe4b9f764739b56b3d7f88910014e74");eq("author.members",author.records.length,19);
for(const r of author.records){eq("author.member."+r.path+".identity",H.ident(r.body),r.identity);eq("author.member."+r.path+".body",S(r.identity.git_blob),r.body);}
const parentPeer=J("0ceb62add43ac2c4a2ed4129532eeddfd7f7be82"),parentDecision=J("d3c271e3905a24dbde56ddbc55c32c2187b1ea7e"),parentReceipt=J("b26761309ec2e469c232e0503e037395f57c5304");
eq("parent.peer_status",parentDecision.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("parent.peer_members",parentPeer.members.length,12);
for(const r of parentPeer.members){eq("parent.peer."+r.path+".identity",H.ident(r.body),r.identity);eq("parent.peer."+r.path+".body",S(r.identity.git_blob),r.body);}
eq("parent.receipt_complete",parentReceipt.complete,H.ident(S("0ceb62add43ac2c4a2ed4129532eeddfd7f7be82")));ok("parent.pending_preserved",J("552176442fba1a2d137ab6bf479b51d5040545b1").parent.independent_peer.startsWith("PENDING_AT_CONSTRUCTION"));
const math=J("e4b0509ebcb7c60874c1fbc32ddf1667e402e33d");eq("math.original_source",math.source,H.ident(originalSource));eq("math.topics",math.topics.length,34);eq("math.finding",math.finding,H.ident(S("6575f3fd7bb34f74ac6523222b4b0d0c39e19eb8")));
for(const p of ["6575f3fd7bb34f74ac6523222b4b0d0c39e19eb8","652bd4d4b704458d17d4677273d9a1132755dafa","e4b0509ebcb7c60874c1fbc32ddf1667e402e33d","552176442fba1a2d137ab6bf479b51d5040545b1","4452dfe23857748288be38d15b8a3bbccd0bf352","4c794b611e8f2b14e64c0c06d4ac23d3bbd23d84"]){const d=J(p);for(const f of ["native","host","provider","ref","enumeration"])eq("scope."+p+"."+f,d.execution[f],0);}

const repairComplete=J("263280810952ffb50d8a5bf2aea61358d67475b9"),repairReceipt=J("dbc960301ba771ecef70cac8eb5295f58919d788"),repairDecision=J("3089dd1505dfee080735f0b738647dc57af20bca"),repairRepro=J("8307e9b10eb1c49924fef013ec0aec24a077947d");
eq("selected.source",M.selection.source,repair.source.after.git_blob);eq("selected.API",M.selection.api,repair.api.after.git_blob);
eq("repair.members.count",repairComplete.members.length,8);
for(const r of repairComplete.members){eq("repair.member."+r.path+".identity",H.ident(r.body),r.identity);eq("repair.member."+r.path+".body",S(r.identity.git_blob),r.body);}
eq("repair.receipt.complete",repairReceipt.complete,H.ident(S("263280810952ffb50d8a5bf2aea61358d67475b9")));
eq("repair.author_repro.byte_exact",repairRepro.byte_exact,true);eq("repair.author_repro.actual",repairRepro.actual_report,H.ident(S("19b4c93bd98377facbd91e8ffbbe3bca4ab37e9e")));eq("repair.author_repro.counts",repairRepro.counts,J("19b4c93bd98377facbd91e8ffbbe3bca4ab37e9e").counts);
eq("repair.author_report.counts",[repairRepro.counts.checks,repairRepro.counts.passed,repairRepro.counts.failed],[3976,3976,0]);
const originalCheck=J("ee8e718cf0d0966f827bea923461f716ea4d85dd");
eq("original_review.failure_counts",[originalCheck.checks,originalCheck.passed,originalCheck.failed],[6835,6834,1]);
eq("original_review.only_finding",originalCheck.failures,[{id:"projection.required_NineBand_field",pass:false,actual:"currentBand.1",expected:"currentBand.1.1"}]);
eq("repair.acknowledged_type_finding",repairDecision.finding.original_expression,"currentBand.1");eq("repair.acknowledged_projection",repairDecision.finding.corrected_expression,"currentBand.1.1");
const failed=checks.filter(c=>!c.pass);
return {schema:"p196.r457_independent_source_report.v1",status:failed.length?"CHANGES_REQUESTED_SOURCE_TYPE_FINDING":"PASS_INDEPENDENT_SOURCE_API_DATA_ONLY_UNCOMPILED",source:H.ident(source),input_manifest:H.ident(JSON.stringify(M,null,2)+"\n"),checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,results:checks,counts:{inputs:M.inputs.length,complete_contracts:266,owners:59,own:12,imported:254,reference_consumers:2,public:counts(pub),full:counts(full),mathematical_scope_topics:34,original_author_report:[6096,6096]},limitations:"Source/API/text evidence only. The sole constructor correction is verified against its exact inverse; the original failure remains preserved. No new transport, count, branch occurrence, global exclusion or Lean/native admission.",execution:{native:0,lean:0,kernel:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
};
