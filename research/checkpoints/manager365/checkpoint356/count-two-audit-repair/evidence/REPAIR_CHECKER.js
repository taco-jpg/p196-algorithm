function check(I,M){
const {H,P}=Function(I.ROOT_HELPER)(),A=JSON.parse(I.API),PA=JSON.parse(I.PARENT_API),GA=JSON.parse(I.GENERIC_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),norm=s=>P.scanLean(s).replace(/\s+/g," ").trim(),clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
const owners={};for(const row of M.inputs){ck("identity/"+row.role,eq(H.ident(I[row.role]),row.identity));owners[row.identity.git_blob]=I[row.role];}
for(const d of [...A.declarations,...A.used_contracts]){const raw=owners[d.owner];if(typeof raw!=="string")throw Error("MISSING_OWNER:"+d.owner);const got=P.apiDecl(raw,d.name,d.owner);got.body=clean(got.body);got.declaration=clean(got.declaration);for(const field of Object.keys(got))ck("contract/"+d.qualified+"/"+field,eq(got[field],d[field]));}
const own=n=>{const d=A.declarations.find(x=>x.name===n);if(!d)throw Error("MISSING_DECL:"+n);return d;};
const count=s=>{const bs=P.assertionBlocks(s);let args=0,bodies=0,terminal=0;for(const b of bs){const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;let dep=0,at=-1;for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))dep++;else if(")]}".includes(t[j]))dep--;else if(dep===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}}if(at<0)throw Error("NO_ASSIGNMENT");const body=t.slice(at+2);if(/\brfl\b/.test(body)||/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(body))bodies++;if(/^\s*by\s+(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(body))terminal++;}return {counts:[bs.length,args,bodies],terminal};};
const pc=count(I.PUBLIC),fc=count(I.FULL),rpc=count(I.PARENT_FULL),gpc=count(I.GENERIC_FULL);
ck("audit/public-counts",eq(pc.counts,[3,41,2]),pc);
ck("audit/full-counts",eq(fc.counts,[606,6656,354]),fc);
ck("audit/full-terminal",fc.terminal===348);
ck("audit/root-parent-counts",eq(rpc.counts,[539,5667,315]),rpc);
ck("audit/generic-parent-counts",eq(gpc.counts,[463,4700,266]),gpc);
const pubs=A.declarations.filter(d=>!d.header.startsWith("private ")),pb=P.assertionBlocks(I.PUBLIC);
ck("audit/public-inventory",pubs.length===3&&pb.length===3);
for(let i=0;i<pubs.length;i++){const d=pubs[i],ex=P.publicExample(d);ck("audit/public-statement/"+d.name,norm(pb[i])===norm(ex));ck("audit/full-statement/"+d.name,I.FULL.includes(ex));ck("audit/public-query/"+d.name,I.PUBLIC.includes("#print axioms "+d.qualified));ck("audit/full-query/"+d.name,I.FULL.includes("#print axioms "+d.qualified));}
ck("audit/public-reproduce",G.public_prefix+pubs.map((d,i)=>P.publicExample(d)+(G.public_separators[i]??"")).join("")+G.public_suffix===I.PUBLIC);
const U=G.full_union,rb=P.assertionBlocks(I.PARENT_FULL),gb=P.assertionBlocks(I.GENERIC_FULL);
ck("audit/full-reproduce",U.full_prefix+I.PARENT_FULL+U.full_suffix===I.FULL);
ck("audit/root-contained-literal",I.FULL.includes(I.PARENT_FULL));
ck("audit/union-mapping-size",U.mapping.length===463);
const delta=[];let shared=0;for(const map of U.mapping){const b=gb[map.generic_index];ck("union/generic-id/"+map.generic_index,map.normalized_identity?eq(H.ident(norm(b)),map.normalized_identity):eq(H.ident(b),map.identity));if(map.disposition==="LITERAL_STATEMENT_ALREADY_IN_ROOT_PARENT"){shared++;ck("union/shared/"+map.generic_index,norm(rb[map.parent_index])===norm(b));}else{delta.push(map.generic_index);ck("union/appended/"+map.generic_index,U.full_suffix.includes(b));}}
ck("audit/union-shared",shared===399);ck("audit/union-delta",delta.length===64);ck("audit/union-contexts",U.contexts.length===64&&U.contexts.every(c=>c.namespace_stack.length===0));ck("audit/union-total",539+delta.length+pubs.length===606);
const ep=own("seventeen_high_eighteen_kappa_zero_count_two_predecessor"),data=own("SeventeenHighEighteenKappaZeroCountTwoPredecessorData"),pred=own("KappaZeroCountTwoPredecessorAt"),sup=own("supplied_count_two_predecessor"),parent=PA.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_two"),generic=GA.own_declarations.find(d=>d.name==="earlier_q_one_previous_ports");
ck("source/no-unverified-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|by_contra)\b/.test(P.scanLean(I.SOURCE)));
ck("source/direct-imports",I.SOURCE.startsWith("import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoEntry\nimport P196.Direct196Nongrowth.TwoEntryEarlierQOnePredecessor\n"));
ck("source/own-count",A.declarations.length===4);ck("source/used-count",A.used_contracts.length===189);
ck("source/original17",ep.arity===17&&eq(ep.args,parent.args));
ck("source/whole-parent-first",ep.type==="("+parent.type+") ∧\n    SeventeenHighEighteenKappaZeroCountTwoPredecessorData L W P a r u v q h p g b");
ck("source/full-parent-contract",eq(A.original17_parent,parent));
ck("source/full-generic-contract",eq(A.generic_public,generic)&&generic.arity===20);
ck("source/private-supplier29",sup.arity===29&&sup.header.startsWith("private theorem"));
ck("source/count-two-conditional",data.body.includes("(count = 2 → 7 ≤ i ∧"));
ck("source/preserve-count-bound",data.body.includes("EighteenKappaZeroAProfileAt L a (i + 2 * count) ∧ count ≤ 2 ∧"));
ck("source/no-false-conclusion",!data.body.includes("False")&&!pred.body.includes("False"));
ck("source/entry-first",pred.body.startsWith("KappaZeroCountTwoEntryAt L W P a r u v q h p g s ∧"));
for(const token of ["EarlierQOneActualPorts L W a r u v (s - 6)","HighNineU11EarlierQOneAt W P q h p g (s - 6)","q (s - 7) ≠ 12","FlatNineAt P h p g (s - 6)","(q (s - 7) = 8 ∨ q (s - 7) = 17)","EarlierQOnePredecessorAt L W a r u v q (s - 6)"])ck("predicate/"+token,pred.body.includes(token));
for(const token of ["have retainedEntry := entry","rcases entry with ⟨_aProfile, _rFive, _rNine, middle, far, farA⟩","have previous : s - 6 - 1 = s - 7 := by omega","have actualAtS : EarlierQOneActualPorts L W a r u v (s - 6) := by","rw [previous]","exact ⟨by omega, by omega, uNine, vZero, uOrdinary, vOrdinary,\n      uReflected, vReflected, rNine, rOrdinary, rReflected, farA.1, farA.2⟩","have atIndex : 4 + (i - 6) = s - 6 := by omega","have nextIndex : 5 + (i - 6) = s - 5 := by omega","have previousIndex : 3 + (i - 6) = s - 7 := by omega","simpa only [atIndex] using qOne","simpa only [nextIndex] using middle.2.1","simpa only [nextIndex] using middle.1","simpa only [atIndex] using actualAtS","have shared := earlier_q_one_previous_ports L W P a r u v q h p g k (i - 6)\n    old.1.1.1 before (by omega) qOneAt qEightAt flatAt actualAt","rw [atIndex, previousIndex] at shared","exact ⟨retainedEntry, shared⟩"])ck("supplier/"+token,sup.body.includes(token));
for(const token of ["have retained := seventeen_high_eighteen_kappa_zero_count_two\n    L W P J a r u v q h p g b c e f old","refine ⟨retained, ?_⟩","retained.2 k hk exited before i highExit","supplied.2 count positive bounded walk eighteen","intro regularNine uOutZero vOutOne nextVFourteen kappaZero","profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero","refine ⟨known.1, known.2.1, ?_⟩","intro countTwo","have exactEntry := known.2.2 countTwo","have lastA := incoming.1.1.2.2.1","have room := lastA.2.1","refine ⟨exactEntry.1, ?_⟩","i k count (i + 2 * count) old hk before countTwo rfl sameExit\n    exactEntry.1 room exactEntry.2"])ck("endpoint/"+token,ep.body.includes(token));
ck("supply/source",eq(S.source,H.ident(I.SOURCE)));ck("supply/original17",S.original_input_count===17&&eq(S.original_input_names,ep.args));ck("supply/no-new-inlets",S.new_caller_inlets.length===0&&S.independent_rows.length===0&&S.new_count_or_clock.length===0);ck("supply/actual13",S.actual_fields.length===13);ck("supply/four-terminal",S.terminal.length===4);
ck("inverse/empty-preimage",eq(V.preimage,H.ident("")));ck("inverse/postimage",eq(V.postimage,H.ident(I.SOURCE)));ck("inverse/forward",V.forward.offset_utf16===0&&V.forward.delete===""&&V.forward.text===I.SOURCE);ck("inverse/backward",V.inverse.offset_utf16===0&&V.inverse.delete===I.SOURCE&&V.inverse.text==="");
ck("argument/topics",T.topics.length===22&&new Set(T.topics.map(t=>t.id)).size===22);ck("argument/source",eq(T.source,H.ident(I.SOURCE)));
ck("qualification/source-only",A.status==="SOURCE_ONLY_UNCOMPILED"&&!A.execution.lean&&!A.execution.emitted_axioms&&A.execution.admission_delta===0&&A.execution.native===0);

const repair=JSON.parse(I.AUDIT_REPAIR),ownOpen="open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoPredecessor";
for(const d of A.declarations.filter(d=>!d.header.startsWith("private "))){const ex=P.publicExample(d);ck("audit/own-visible/public/"+d.name,I.PUBLIC.indexOf(ownOpen)>=0&&I.PUBLIC.indexOf(ownOpen)<I.PUBLIC.indexOf(ex));ck("audit/own-visible/full/"+d.name,I.FULL.indexOf(ownOpen)>=0&&I.FULL.indexOf(ownOpen)<I.FULL.indexOf(ex));}
for(const op of repair.operations){const before=op.file==="public"?I.ORIGINAL_PUBLIC:I.ORIGINAL_FULL,after=op.file==="public"?I.PUBLIC:I.FULL;ck("repair/"+op.file+"/before",eq(H.ident(before),op.before));ck("repair/"+op.file+"/after",eq(H.ident(after),op.after));ck("repair/"+op.file+"/literal-insert",before.slice(0,op.offset_utf16)+op.insert+before.slice(op.offset_utf16)===after);ck("repair/"+op.file+"/literal-inverse",after.slice(0,op.offset_utf16)+after.slice(op.offset_utf16+op.insert.length)===before);}
ck("repair/source-unchanged",repair.source_changed===false&&eq(repair.source,H.ident(I.SOURCE)));
return {schema:"p196-source-data-check-report-v1",selected:H.ident(I.SOURCE),qualification:"Source/DATA identities and structural checks only. No Lean compilation, kernel acceptance, emitted axiom checks, or admission.",totals:{passed:checks.filter(c=>c.pass).length,total:checks.length},counts:{public:pc,full:fc,root_parent:rpc,generic_parent:gpc},topics:T.topics,checks};
}
