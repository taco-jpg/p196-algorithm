function check405(I,H,E,R,X,F) {
 const checks=[];
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),...(JSON.stringify(a)===JSON.stringify(b)?{}:{expected:b,actual:a})});
 const yes=(id,b)=>checks.push({id,pass:!!b});
 const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const parse=b=>{const p=R.topBoundary(b,"assign"),h=b.slice(7,p).trim(),c=R.topBoundary(h,"colon");if(p<0||c<0)throw Error("incomplete assertion");return{binders:h.slice(0,c).trim(),type:h.slice(c+1).trim(),args:E.binderArgs(h.slice(0,c).trim()),proof:b.slice(p+2).trim().replace(/^by\s*/,"")};};
 const audit=s=>{const blocks=X(s),queries=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim()),records=blocks.map(parse);return{blocks,queries,records,counts:[blocks.length,records.reduce((z,r)=>z+r.args.length,0),records.filter(r=>/^(?:exact (?:Iff\.rfl|rfl)$|funext\b|constructor\b)/.test(r.proof)).length]};};
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),C=JSON.parse(I.AUTHOR_COMPLETE),T=JSON.parse(I.AUTHOR_RECEIPT),PA=JSON.parse(I.PARENT_API);
 eq("selected source pin",H.ident(I.SOURCE).git_blob,"f90ea4c3bc48b689e33df1fa2129472ad7a9f560");
 eq("complete pin",H.ident(I.AUTHOR_COMPLETE).git_blob,"488a86f7adbf6ffe9acbd5ff879b1ee16d7eb1c2");
 eq("receipt pin",H.ident(I.AUTHOR_RECEIPT).git_blob,"4d7ed19e68852c9bad7e9a015de2c7bee4d1bb19");
 eq("complete receipt identity",H.ident(I.AUTHOR_COMPLETE),T.complete);
 eq("author record count",C.records.length,26);eq("receipt record count",T.record_count,26);
 C.records.forEach((m,i)=>{
  eq("member identity "+m.path,H.ident(m.body),m.identity);
  eq("standalone whole body "+m.path,I.READBACKS[i].body,m.body);
  eq("receipt record "+m.path,{path:m.path,...m.identity,whole_read_rehash_pass:true},T.records[i]);
 });
 const named={SOURCE:"SOURCE.lean",PUBLIC:"NEW_PUBLIC.lean",FULL:"FULL_AUDIT.lean",API:"FULL_API.json",INVERSE:"EXACT_INVERSE.json",SUPPLY:"SAME_SUPPLY.json",PARTIAL:"history/PARTIAL_266.lean",UPSTREAM:"parents/UPSTREAM_20EF.lean",ACTUAL:"parents/ACTUAL_B587.lean",INCOMING:"parents/ACCEPTED_INCOMING_EA92.lean",DONOR:"parents/HELPER_DONOR_756988.lean",SYSTEM:"parents/SYSTEM_D693.lean",STEP:"parents/SAME_NONGROWING_OWNER_618E.lean",PARENT_API:"parents/B587_FULL_API.json"};
 for(const [k,p]of Object.entries(named))eq("selected embedded "+k,I[k],C.records.find(m=>m.path===p).body);
 for(const [k,p]of [["SOURCE","source"],["PUBLIC","public_audit"],["FULL","full_audit"],["API","api"],["INVERSE","inverse"]])eq("receipt selection "+k,H.ident(I[k]),T.selected[p]);
 eq("API source",H.ident(I.SOURCE),A.source);
 const module="P196.Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor",namespace="Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor";
 eq("source imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts"]);
 eq("source options",[...I.SOURCE.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false"]);
 yes("explicit PostReturn owner",I.SOURCE.includes("open Direct196Nongrowth.TwoEntryActualTenContinuation\n"));
 const masked=R.maskLeanPreservingLength(I.SOURCE);
 yes("no admission or unsafe proof",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s|^unsafe\s)/m.test(masked));
 const names=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_]\w*)/gm)].map(m=>m[1]);
 const partialNames=[...I.PARTIAL.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_]\w*)/gm)].map(m=>m[1]);
 const ds=names.map(n=>E.apiDecl(I.SOURCE,n,A.source.git_blob)),lookup=n=>ds.find(d=>d.name===n);
 eq("declaration count",ds.length,21);eq("partial declaration count",partialNames.length,19);
 eq("exact append declaration names",names.filter(n=>!partialNames.includes(n)),["EightSevenAcceptedData","eight_seven_accepted_predecessor"]);
 const publicNames=[...I.SOURCE.matchAll(/^(?:def|theorem) ([A-Za-z_]\w*)/gm)].map(m=>m[1]);
 eq("public names",publicNames,A.public.map(d=>d.name));eq("public count",publicNames.length,5);
 eq("private count",A.private.length,16);
 for(const n of partialNames){const old=E.apiDecl(I.PARTIAL,n,V.baseline.git_blob),d=lookup(n);for(const k of ["header","binders","args","arity","type","body","declaration"])eq("unchanged partial "+n+" "+k,d[k],old[k]);}
 for(const d of ds){const m=[...A.public,...A.private].find(x=>x.name===d.name);yes("API entry "+d.name,!!m);eq("namespace "+d.name,d.namespace,namespace);for(const k of ["qualified","kind","header","binders","args","arity","type","body","declaration"])eq("API "+d.name+" "+k,d[k],m?.[k]);}
 const pub=audit(I.PUBLIC),full=audit(I.FULL),prior=audit(I.PARENT_FULL);
 eq("new complete inventory",pub.counts,[5,35,4]);eq("full complete inventory",full.counts,[251,1929,140]);eq("inherited complete inventory",prior.counts,[246,1894,136]);
 eq("public queries",pub.queries.length,5);eq("full queries",full.queries.length,251);eq("distinct full queries",new Set(full.queries).size,251);
 eq("API counts",A.counts,{new:{queries:5,arguments:35,bodies:4},inherited:{queries:246,arguments:1894,bodies:136},full:{queries:251,arguments:1929,bodies:140}});
 eq("API public audit",H.ident(I.PUBLIC),A.audits.public);eq("API full audit",H.ident(I.FULL),A.audits.full);eq("API parent full audit",H.ident(I.PARENT_FULL),A.audits.parent_full);
 eq("parent peer audit",H.ident(I.PARENT_FULL),JSON.parse(I.ACTUAL_PEER).selected.full_audit);
 for(let i=0;i<prior.blocks.length;i++){eq("inherited complete assertion "+(i+1),full.blocks[i],prior.blocks[i]);eq("inherited axiom query "+(i+1),full.queries[i],prior.queries[i]);}
 for(let i=0;i<pub.blocks.length;i++){const d=lookup(publicNames[i]);eq("new full assertion "+d.name,pub.blocks[i],E.publicExample(d));eq("appended assertion "+d.name,full.blocks[prior.blocks.length+i],pub.blocks[i]);eq("public query "+d.name,pub.queries[i],d.qualified);eq("appended query "+d.name,full.queries[prior.queries.length+i],d.qualified);eq("assertion arguments "+d.name,pub.records[i].args,d.args);}
 eq("literal inherited full construction",I.FULL,V.audit_construction.prefix+I.PARENT_FULL+V.audit_construction.suffix);
 eq("new import prefix",V.audit_construction.prefix,"import "+module+"\n");
 yes("carry canonical owner",!I.FULL.includes("FoldedDecimal.carry")&&I.FULL.includes("#print axioms DecimalDigits.carry\n"));
 let body=I.PARTIAL;eq("inverse baseline",H.ident(body),V.baseline);eq("inverse selected",H.ident(I.SOURCE),V.selected);eq("inverse span count",V.spans.length,2);
 for(const o of V.spans){eq("inverse before "+o.label,body.slice(o.offset_in_current_utf16,o.offset_in_current_utf16+o.before.length),o.before);eq("before span identity "+o.label,H.ident(o.before),o.before_identity);eq("after span identity "+o.label,H.ident(o.after),o.after_identity);body=body.slice(0,o.offset_in_current_utf16)+o.after+body.slice(o.offset_in_current_utf16+o.before.length);}
 eq("exact whole forward inverse",body,I.SOURCE);
 for(const o of [...V.spans].reverse()){eq("reverse before "+o.label,body.slice(o.offset_in_current_utf16,o.offset_in_current_utf16+o.after.length),o.after);body=body.slice(0,o.offset_in_current_utf16)+o.before+body.slice(o.offset_in_current_utf16+o.after.length);}
 eq("exact whole reverse inverse",body,I.PARTIAL);
 for(const n of ["Cell","actual_ng_cell"]){const d=lookup(n),old=E.apiDecl(I.DONOR,n,"donor"),m=A.copied_helpers.find(x=>x.name===n);eq("literal helper body "+n,d.declaration,old.declaration);eq("helper metadata "+n,m.selected_declaration,d.declaration);eq("donor metadata "+n,m.donor_declaration,old.declaration);eq("donor source "+n,H.ident(I.DONOR),m.donor);}
 const ownerBodies=[I.UPSTREAM,I.INCOMING,I.SYSTEM,I.DONOR,I.ACTUAL];
 for(const m of A.used_public){const s=ownerBodies.find(b=>H.ident(b).git_blob===m.source.git_blob);yes("used source available "+m.qualified,!!s);const d=E.apiDecl(s,m.name,m.source.git_blob);for(const k of ["qualified","header","binders","args","arity","type","body","declaration"])eq("used API "+m.qualified+" "+k,d[k],m[k]);}
 const foundation=JSON.parse(I.FOUNDATION_SPANS);
 eq("Foundation source",H.ident(I.FOUNDATION),foundation.source);
 for(const s of foundation.spans){eq("Foundation owner span "+s.name,I.FOUNDATION.slice(s.offset_utf16,s.offset_utf16+s.declaration.length),s.declaration);eq("Foundation span identity "+s.name,H.ident(s.declaration),s.span_identity);}
 eq("SameNongrowingFourStep owner",H.ident(I.STEP),S.exact_owner.source);
 yes("SameNongrowingFourStep full declaration",I.STEP.includes(S.exact_owner.declaration));
 yes("true K equals L",S.exact_owner.declaration.includes("e K ∧ K = L ∧"));
 const phase=E.apiDecl(I.ACTUAL,"TenEightSevenAncestorPhaseAt","b587"),actual=E.apiDecl(I.ACTUAL,"ActualTenEightSevenAncestorHistory","b587"),parentMain=E.apiDecl(I.ACTUAL,"retain_same_ten_eight_seven_ancestor","b587");
 const fields=F.rightSpineFields(phase.body,R.maskLeanPreservingLength),af=F.rightSpineFields(actual.body,R.maskLeanPreservingLength);
 eq("retained actual phase arity",fields.length,93);eq("retained actual endpoint arity",af.length,41);
 eq("Original9 binders",parentMain.binders,S.original_nine.binders);eq("Original9 arguments",parentMain.args,["t","P","d","p","g","ht","old","fourth","start"]);eq("Original9 metadata",PA.original_nine_binders,S.original_nine.binders);
 for(const x of S.guarded_inputs)yes("literal existing guarded supply "+x.selected,I.ACTUAL.includes(x.literal_field));
 const field=(n,txt)=>eq("SAME pointwise field "+n,norm(fields[n-1].text||fields[n-1].name),norm(txt));
 field(62,"a");field(63,"L");field(64,"Canonical (orbit 196 (t - 9)) a L");field(69,"101 ≤ t - 9");
 field(72,"GrowingTenJoin L (carry (columnSum w W) 5) (columnSum a L) (columnSum r M) (columnSum u U)");
 field(82,"b");field(83,"K");field(84,"SameNongrowingFourStep (t - 9) L a b K [10,18,9,12] [5,9,4,16]");
 field(85,"c");field(86,"H");field(87,"SameNongrowingFourStep ((t - 9) - 1) K b c H [5,9,4,16] [2,14,11,17]");
 yes("guarded system field 79",fields[78].text.includes("columnSum w W 4 = 8 →")&&fields[78].text.includes("EightEntrySystem L W P"));
 yes("guarded incoming field 88",fields[87].text.includes("EightAcceptedIncoming L (columnSum a L) (columnSum b K)"));
 yes("guarded residual field 90",fields[89].text.includes("EightFifteenEightPorts L W P"));
 yes("whole prior returns field 92",fields[91].text.includes("EightAllLowReturnData W P"));
 yes("new ancestor field 93",fields[92].text.includes("columnSum w W 7 = 7 →")&&fields[92].text.includes("EightSevenAncestorData L W P"));
 eq("SAME parameter substitution",S.parameter_substitution,{a:"columnSum a L",r:"columnSum r M",u:"columnSum u U",v:"columnSum v V",q:"columnSum w W",h:"columnSum d P",p:"p",g:"g",b:"columnSum b K"});
 const main=lookup("eight_seven_accepted_predecessor");
 eq("full main binders",main.binders,S.selected_input);eq("full main result",main.type,S.selected_result);
 const oldType=main.binders.slice(main.binders.indexOf("(old :")+6,-1).trim(),first=F.rightSpineFields(main.type,R.maskLeanPreservingLength)[0].text;
 eq("entire old conjunction first",norm(first.slice(1,-1)),norm(oldType));yes("literal old constructor",main.body.includes("refine ⟨old, ?_⟩"));
 eq("main full argument order",main.args,["L","W","P","a","r","u","v","q","h","p","g","b","old"]);
 yes("guarded increment only",main.type.endsWith("(q 7 = 7 → EightSevenAcceptedData L W P a r u v q h p g b)"));
 const systemFields=F.rightSpineFields(E.apiDecl(I.SYSTEM,"EightEntrySystem","system").body,R.maskLeanPreservingLength);
 eq("system ordered field count",systemFields.length,16);
 const systemNames=F.proofTupleNames(main.body,"rcases copiedSystem with");
 eq("system destructure count",systemNames.length,systemFields.length);
 eq("room binder",systemNames[0],"room");eq("room exact",norm(systemFields[0].text),"8 < L");eq("entry final binder",systemNames[15],"entry");
 const entryFields=F.rightSpineFields(E.apiDecl(I.SYSTEM,"EightEntryPorts","system").body,R.maskLeanPreservingLength);
 const entryNames=F.proofTupleNames(main.body,"rcases entry with");eq("entry destructure count",entryNames.length,entryFields.length);eq("entry low5 binder",entryNames[9],"ql5");eq("entry low5 exact",entryFields[9].text,"carry q 5 = 0");
 const portsFields=F.rightSpineFields(E.apiDecl(I.DONOR,"EightFifteenEightPorts","donor").body,R.maskLeanPreservingLength);
 eq("ports a5 field",portsFields[2].text,"a 5 = 16");
 yes("zero-index join internally supplied",main.body.includes("simpa only [ql5] using old.2.1"));
 eq("high-fifth invocation count",(main.body.match(/eight_entry_accepted_high_fifth/g)||[]).length,1);
 yes("SAME high-fifth inputs",main.body.includes("L W P a r u v q h p g b system joined old.2.2"));
 yes("SAME returned ancestor data",main.body.includes("have data := old.1.2.2.2 q77"));
 const incoming=E.apiDecl(I.INCOMING,"EightAcceptedIncoming","incoming"),inf=F.rightSpineFields(incoming.body,R.maskLeanPreservingLength),inn=F.proofTupleNames(main.body,"rcases copiedIncoming with");
 eq("incoming destructure count",inn.length,inf.length);eq("incoming first four names",inn.slice(0,4),["ab","terminal","mapB","b0"]);
 eq("SAME B admissible",inf[0].text,"Admissible L b");eq("SAME B terminal",inf[1].text,"carry b L = 0");eq("SAME B map",norm(inf[2].text),"(∀ i, i < L → nextColumns b L i = a i)");eq("SAME B head",inf[3].text,"b 0 = 5");
 for(const j of [4,5,6,7,8]){yes("true B cell "+j,main.body.includes("actual_ng_cell L b "+j+" ab terminal"));yes("true SAME B map "+j,main.body.includes("rw [mapB "+j+" "));}
 eq("only five coefficient-map extractions",(main.body.match(/actual_ng_cell L b/g)||[]).length,5);yes("no coefficient9 map",!main.body.includes("mapB 9")&&!main.body.includes("actual_ng_cell L b 9"));
 yes("B8 public cell from same c8",main.body.includes("have bcell : EightSevenBCell L a b := c8"));
 yes("phase from same ancestor",main.body.includes("bprefix_from_cells L a b c4 c5 c6 c7 data.2.1"));
 const datum=lookup("EightSevenAcceptedData");
 yes("whole prior ancestor first",datum.body.startsWith("EightSevenAncestorData L W P a r u v q h p g ∧"));
 yes("universal same supplied return",datum.body.includes("∀ returnIndex, FirstGReturn P g 7 returnIndex →"));
 yes("complete PostReturn at same return",datum.body.includes("RetainedPostReturn W P q h p g 7 returnIndex ∧"));
 yes("immediate only conditional",datum.body.includes("(returnIndex = 8 → EightSevenBImmediate L a r b)"));
 yes("same first-return application",main.body.includes("have retained := data.2.2 returnIndex first"));
 yes("retained PostReturn constructor",main.body.includes("refine ⟨retained.1, ?_⟩"));
 yes("same immediate table and phase",main.body.includes("bphase c8 selected.1 selected.2.1"));
 const table=E.apiDecl(I.UPSTREAM,"ImmediateAncestorTable","20ef");
 eq("existing immediate table row count",(table.body.match(/\(q 8 = /g)||[]).length,11);
 yes("full eleven rows retained through data",main.body.includes("refine ⟨data, incoming, bphase, bcell, ?_⟩"));
 const room=lookup("accepted_eighth_endpoint_room");
 yes("room reflection true index8",room.body.includes("admissible.2.2.2.1 8 room"));
 yes("room only L9 boundary",room.body.includes("have width : L = 9 := by omega"));
 yes("room reflected zero",room.body.includes("have index : L - 1 - 8 = 0 := by omega"));
 yes("room same head contradiction",room.body.includes("rw [index, head] at mirror")&&room.body.includes("exact notFive mirror"));
 const immediate=lookup("EightSevenBImmediate");
 for(const j of [5,6,10,11,15])yes("explicit B8 hole "+j,immediate.body.includes("b 8 ≠ "+j));
 yes("public balance exact",immediate.body.includes("r 8 + 9 * carry a 9 + 10 * (carry b 9 + carry b (L - 8)) =\n    2 * b 8 + 9 + carry b 8 + carry b (L - 9)"));
 yes("two high18 forks preserved",immediate.body.includes("a 6 = 3 ∧ b 4 = 9 ∧ b 5 = 7 ∧ b 6 = 11")&&immediate.body.includes("a 6 = 12 ∧ b 4 = 4 ∧ b 5 = 8 ∧ b 6 = 6"));
 const six=lookup("b_eighth_not_six");
 yes("six exclusion uses same prefix",six.binders.includes("(bphase : EightSevenBPrefix L a b)"));
 yes("six exclusion uses A7 low branch",six.binders.includes("(lowImage : a 7 = 9 → a 8 ≤ 9)"));
 yes("six considers all prefix arms",six.body.includes("three | twelve")&&six.body.includes("low | high"));
 eq("raw peer exact reused source",JSON.parse(I.RAW_PEER).selected.source,H.ident(I.UPSTREAM));
 eq("actual peer exact reused source",JSON.parse(I.ACTUAL_PEER).selected.source,H.ident(I.ACTUAL));
 eq("raw peer status",JSON.parse(I.RAW_PEER).verdict,"PASS_SOURCE_API_ONLY_UNCOMPILED");eq("actual peer status",JSON.parse(I.ACTUAL_PEER).verdict,"PASS_SOURCE_API_ONLY_UNCOMPILED");
 eq("API no native counts",Object.values(A.execution),[0,0,0,0,0,0,0]);
 return {schema:"p196.392.q77-Ba.independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_TEXT_DATA_API_ONLY":"CHECK_FAILURE",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,inventory:{public:pub.counts,inherited:prior.counts,full:full.counts,partial_declarations:partialNames.length,all_declarations:ds.length,actual_phase_fields:fields.length,actual_endpoint_fields:af.length},scope:"Reproducible text, identity, literal API, field, inverse and audit comparisons only; mathematical obligations are separately reviewed. No Lean, host, provider, fixture, ref or native activity."};
}
return {check405};