return function(inputs,H,P,A,F){
 const tests=[];const add=(name,pass,detail)=>tests.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const norm=s=>s.replace(/\s+/g," ").trim();
 const decls=s=>P.scan(s).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [name,v] of Object.entries(inputs))add("identity "+name,same(H.ident(v.body),v.identity));
 const src=inputs.source.body,ds=decls(src),own=ds.filter(d=>!d.private),pd=decls(inputs.parentSource.body),draft=decls(inputs.draftSource.body);
 const pub=A(inputs.publicAudit.body,P),full=A(inputs.fullAudit.body,P),base=A(inputs.parentFull.body,P);
 const api=JSON.parse(inputs.api.body),inv=JSON.parse(inputs.inverse.body),supply=JSON.parse(inputs.supply.body);
 const parentTheorem=pd.find(d=>d.name==="same_seventeen_outer_seven"),newTheorem=ds.find(d=>d.name==="same_seventeen_outer_eight"),newData=ds.find(d=>d.name==="SeventeenOuterEightData");
 add("source status explicit",src.includes("SOURCE_ONLY_UNCOMPILED"));
 add("single direct selected import",same([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenIncomingSeven"]));
 add("autoImplicit false",src.includes("set_option autoImplicit false"));
 add("async false",src.includes("set_option Elab.async false"));
 add("no proof placeholder",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b)/.test(src));
 add("no reserved prefix declaration",!/(?:have|let|\()\s+prefix\s*:/.test(src));
 add("ten declarations",ds.length===10);
 add("two public declarations",own.length===2);
 add("public arguments24",own.reduce((n,d)=>n+d.args.length,0)===24);
 add("same17 named theorem arguments",same(newTheorem.args,parentTheorem.args));
 add("old supplied type exact",newTheorem.binders.includes("(old : "+parentTheorem.type+")"));
 add("whole old result first exact",newTheorem.type==="("+parentTheorem.type+") ∧\n    SeventeenOuterEightData L J a b c e f");
 add("API old type exact",api.old_result_type===parentTheorem.type);
 add("supply old type exact",supply.old_result_type===parentTheorem.type);
 add("old record returned both branches",(src.match(/exact ⟨kept, roomJ/g)||[]).length===2);
 add("no additional caller binders",newTheorem.args.length===17&&newTheorem.args.at(-1)==="old");
 for(const d of ds){
  const saved=api.own.find(x=>x.name===d.name);
  add("API complete header "+d.name,saved?.header===d.header);
  add("API binder order "+d.name,same(saved?.args,d.args));
  add("API full type "+d.name,saved?.type===d.type);
  if(d.kind==="def")add("API full body "+d.name,saved?.body===d.body);
 }
 const helpers=["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell","mapped_flat_cell","mapped_growing_cell"];
 for(const name of helpers){
  const d=ds.find(x=>x.name===name),p=pd.find(x=>x.name===name),m=api.helper_reuse.find(x=>x.name===name);
  add("literal helper "+name,d.declaration===p.declaration);
  add("helper fingerprint "+name,same(H.ident(d.declaration),m.literal_declaration));
  add("helper original owner "+name,same(m.owner_source,inputs.parentSource.identity));
 }
 add("public audit2/24/1",pub.length===2&&pub.reduce((n,a)=>n+a.args.length,0)===24&&pub.filter(a=>/\brfl\b/.test(a.proof)).length===1);
 add("full audit281/2214/154",full.length===281&&full.reduce((n,a)=>n+a.args.length,0)===2214&&full.filter(a=>/\brfl\b/.test(a.proof)||a.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length===154);
 add("public query count2",(inputs.publicAudit.body.match(/^#print axioms /gm)||[]).length===2);
 add("full query count281",(inputs.fullAudit.body.match(/^#print axioms /gm)||[]).length===281);
 for(let i=0;i<pub.length;i++){
  const a=pub[i],d=own[i];
  add("public exact arguments "+d.name,same(a.args,d.args));
  add("public full binder text "+d.name,norm(a.binders)===norm(d.binders));
  add("public query owner "+d.name,a.query===d.qualified);
  add("public own namespace before example "+d.name,a.opens.includes(d.namespace));
  const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  add("public full contract "+d.name,norm(a.type)===norm(expected));
  add("public complete proof call "+d.name,a.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  add("appended complete public example "+d.name,full[base.length+i].block===a.block);
  add("appended query exact "+d.name,full[base.length+i].query===a.query);
 }
 add("279 parent full contracts present",base.length===279);
 for(let i=0;i<base.length;i++)add("literal parent audit "+i+" "+base[i].query,base[i].block===full[i].block&&base[i].query===full[i].query);
 add("canonical carry audit owner",inputs.fullAudit.body.includes("#print axioms DecimalDigits.carry")&&!inputs.fullAudit.body.includes("FoldedDecimal.carry"));
 add("full audit forward exact",inv.full_audit.forward.prepend+inputs.parentFull.body+inv.full_audit.forward.append===inputs.fullAudit.body);
 const pre=inv.full_audit.forward.prepend,post=inv.full_audit.forward.append;
 add("full audit inverse exact",inputs.fullAudit.body.startsWith(pre)&&inputs.fullAudit.body.endsWith(post)&&inputs.fullAudit.body.slice(pre.length,-post.length)===inputs.parentFull.body);
 add("full audit bound parent",same(inv.full_audit.before,inputs.parentFull.identity));
 add("full audit bound successor",same(inv.full_audit.after,inputs.fullAudit.identity));
 for(const n of inv.new_files){const v=n.path.startsWith("P196/")?inputs.source:inputs.publicAudit;add("new file exact "+n.path,n.before===null&&n.body===v.body&&same(n.after,v.identity));}
 let fwd=inputs.draftSource.body;for(const s of inv.prior_draft.spans){add("unique before label "+s.before,fwd.split(s.before).length===2);fwd=fwd.replace(s.before,s.after);}
 add("proof labels forward exact",fwd===src);
 let back=src;for(const s of [...inv.prior_draft.spans].reverse()){add("unique after label "+s.after,back.split(s.after).length===2);back=back.replace(s.after,s.before);}
 add("proof labels inverse exact",back===inputs.draftSource.body);
 for(const d of ds){const p=draft.find(x=>x.name===d.name);add("draft full header preserved "+d.name,p.header===d.header);if(d.kind==="def")add("draft definition preserved "+d.name,p.body===d.body);}
 const dataNames=new Set(["carry",...newData.args]);
 const names=[...newData.body.matchAll(/\b[A-Za-z_][A-Za-z0-9_]*\b/g)].map(m=>m[0]);
 add("new predicate all identifiers bound",names.every(n=>dataNames.has(n)),[...new Set(names.filter(n=>!dataNames.has(n)))]);
 for(const n of newData.args)add("new predicate parameter used "+n,new RegExp("\\b"+n+"\\b").test(newData.body));
 add("new predicate12 full top fields",F(newData.body).length===12);
 add("new field inventory exact",same(F(newData.body),api.new_data_fields));
 const seven=pd.find(d=>d.name==="SeventeenOuterSevenData"),six=decls(inputs.parentSix.body).find(d=>d.name==="SeventeenOuterSixData");
 add("seven old destructure7",F(seven.body).length===7);
 add("six old destructure38",F(six.body).length===38);
 add("six true reflected F7",F(six.body)[37].text==="carry f (J - 7) = 0");
 const snippets=[
 "have roomL : 8 < L := old.1.1.1.1",
 "have incomingB := old.1.1.2.2.1",
 "have incomingC := old.1.2.1",
 "have outer := old.1.2.2.1",
 "have previous := old.1.2.2.2",
 "have seventh := old.2",
 "have _lower : 8 ≤ J := by omega",
 "have width8 : J = 8 := by omega",
 "have terminal8 : carry f 8 = 1 := by simpa only [width8] using endF",
 "mapped_flat_cell L b a 8 ab endB mapB roomL",
 "mapped_flat_cell L c b 8 ac endC mapC roomL",
 "mapped_flat_cell L e c 8 ae endE mapE roomL",
 "mapped_growing_cell J L f e 8 width af endF mapF",
 "rw [fl8, fb7] at cellF",
 "Or.inl ⟨b7, zero rfl⟩",
 "Or.inr ⟨b7, one rfl⟩",
 "Cell b a phase 0 lb bb","Cell c b 0 phase lc bc","Cell e c 1 0 le be","GCell f (phase + 1) e 0 0 lf k bf",
 "have growth : lf = k ∧ f + phase + 1 = e + 9 * k := by omega",
 "k = (f + bf) / 10",
 "c = 3 + be ∧ b = 6 + 2 * be + bc",
 "a = 12 + 4 * be + 2 * bc + bb ∧ be + bc + bb ≤ 2",
 "((4 ≤ e ∧ e ≤ 6) ∨ e = 9) ∧ f + 2 = e + 9 * k"
 ];
 for(const s of snippets)add("exact physical/proof join "+s,src.includes(s));
 add("room derived before all new maps",src.indexOf("have roomJ")<src.indexOf("have cellB := mapped_flat_cell"));
 add("free reflected bit remains public",newData.body.includes("carry f (J - 8) ≤ 1")&&newData.body.includes("f 8 + 2 = e 8 + 9 * carry f (J - 8)"));
 add("true next reflected bit retained",newData.body.includes("carry f (J - 8) = (f 8 + carry f (J - 9)) / 10"));
 add("ordinary reflected synchronization retained",newData.body.includes("carry f 9 = carry f (J - 8)"));
 add("no new Actual wrapper",!src.includes("theorem same_actual_")&&supply.actual_use.additional_original9_input===false);
 add("exact existing actual supplier owner",same(supply.actual_use.actual_source,inputs.actualSupply.identity));
 add("actual SAME canonical F clock",inputs.actualSupply.body.includes("Canonical (orbit 196 (t - 13)) f J"));
 add("actual uses paired-sum F",supply.actual_use.raw_row_binding.f==="columnSum f_digits J"&&inputs.actualSupply.body.includes("(columnSum f J)"));
 add("actual whole history retained",inputs.actualSupply.body.includes("supplied, restricted.2.1, restricted.2.2.2"));
 const cr=JSON.parse(inputs.cacheReport.body);
 add("cache report143/143",cr.checked===143&&cr.passed===143&&cr.failed.length===0);
 add("cache result bounded",cr.status==="BOUNDED_NO_MATCH_DATA_ONLY"&&cr.qualification.includes("not a global absence claim"));
 const manual=[
 "All four SAME coefficient maps and exact terminal carries are extracted from the old record.",
 "The whole old raw result is the literal first conjunct; no new caller binder is introduced.",
 "8<J follows from 8<L, J+1=L and the two conflicting SAME carries if J=8.",
 "Growing cell8 uses the true previous reflected cut J−7, current J−8 and next J−9.",
 "The two cell7 choices correlate B ordinary8, C reflected8 and F7; no independent bits are substituted.",
 "E and B reflected inlet0 give E8+δ≤9 and B8+ε≤9.",
 "The growing mismatch F8=9 would force E8≥11, so ordinary F9 equals reflected F8.",
 "Phase0 forces C8≤4, E8=1, reflected F8=0 and F8=0.",
 "Phase0 retains exact δ/γ/ε formulas and excludes only their impossible simultaneous-one combination.",
 "Phase1 has E8 in4..6 or9 and retains F8+2=E8+9λ.",
 "Phase1 keeps both true λ values in the necessary record and preserves all three ordinary-output balances.",
 "All carries at9 and their reflected indices remain bounded; center overlap is not silently discarded.",
 "Raw f denotes the SAME coefficient row; actual f_digits is joined only through columnSum f_digits J.",
 "The compact actual supplier keeps canonical E2 at t−13 and all old actual-history fields.",
 "Root retains the single Original9 merge; this packet does not author a replacement wrapper.",
 "The fixed-cache no-match does not establish global theorem absence or orbit exclusion.",
 "No numeric enumeration, inverse expansion, native execution or provider replay occurred.",
 "Source/DATA checks are not Lean elaboration or a native admission."
 ];
 return {schema:"p196-q617-cell8-source-data-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",checked:tests.length,passed:tests.filter(t=>t.pass).length,failed:tests.filter(t=>!t.pass),tests,manual_topics:manual,manual_topic_count:manual.length,execution:{javascript_source_data:true,lean:false,host:false,native:0,enumeration:0,provider_replay:0,ref_mutation:0},selected:{source:inputs.source.identity,public_audit:inputs.publicAudit.identity,full_audit:inputs.fullAudit.identity}};
};