function review295(I,H,R){
const out=[];function ck(name,pass,detail){out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),flat=s=>s.replace(/\s+/g," ").trim();
const T=JSON.parse(I.types.body),S=JSON.parse(I.template_supplement.body),definitions={};
for(const[name,t]of Object.entries(T.definition_templates)){
 if(t.parser_body_override)definitions[name]={params:t.parameters,ast:R.parse(t.parser_body_override)};
 else if(t.raw_definition)definitions[name]=R.defFrom(t.raw_definition,name);
 else{const x=S.templates[name];if(!x)throw Error("missing template "+name);definitions[name]={params:x.params,ast:x.ast};}
}
const inline=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x)):a;
const norm=a=>R.normalizer(definitions)(inline(a));
const source=I.source.body,audit=I.audit.body;
const names=["same_complete31_actual_tail_criteria","same_complete31_early_small_obstruction","original_first_hit_complete31_high_join"];
const arities=[35,36,1],decls=names.map(n=>R.declaration(source,n)),lits=names.map(n=>R.declaration(audit,n+"_literal"));
for(let i=0;i<3;i++){
 ck(names[i]+" source/full arity",decls[i].groups.length===arities[i]&&lits[i].groups.length===arities[i]);
 for(let j=0;j<arities[i];j++){const s=decls[i].groups[j],a=lits[i].groups[j];ck(names[i]+" input "+j,s.name===a.name&&eq(norm(s.ast),norm(a.ast)));}
 ck(names[i]+" complete result",eq(norm(decls[i].resultAst),norm(lits[i].resultAst)));
}
ck("exact original31 header occurs in admitted source",I.head.body.includes(T.original31_header));
const parent=R.declaration(T.original31_header+": True := by trivial\n","same_complete_phase_b_transient_reflected_carries");
const parentLit=R.declaration(I.head_audit.body,"literal_same_complete_phase_b_transient_reflected_carries");
ck("original31 and accepted full literal have31 inputs",parent.groups.length===31&&parentLit.groups.length===31);
ck("both new long endpoints retain all31 raw input types",decls.slice(0,2).every(d=>parent.groups.every((g,j)=>g.name===d.groups[j].name&&g.type===d.groups[j].type)));
ck("old accepted31 literal binds all expanded current input predicates",parent.groups.every((g,j)=>g.name===parentLit.groups[j].name&&eq(norm(g.ast),norm(parentLit.groups[j].ast))));
const data=R.defFrom(source,"Original31Data"),conjuncts=a=>a[0]==="op"&&a[1]==="∧"?[...conjuncts(a[2]),...conjuncts(a[3])]:[a],fields=conjuncts(data.ast);
ck("Original31Data has all24 original hypotheses",fields.length===24&&fields.every((a,j)=>eq(norm(a),norm(parent.groups[j+7].ast))));
for(const n of["Original31Data","ActualTail","TailPalindromeCriteria","EarlierHighWitnesses","SelectedFirstHitJoin","EarlySmall"])ck(n+" current definition binds template",eq(R.defFrom(source,n).ast,definitions[n].ast));
for(const n of["Canonical","Admissible","Palindrome","IsLychrel"])ck(n+" exact original Foundation definition",flat(I.foundation.body).includes(flat(T.definition_templates[n].raw_definition)));
ck("nullary conjecture exact Foundation definition",flat(I.foundation.body).includes(flat(T.nullary_conjecture.raw)));
ck("existing type reader bytes retained",H(T.reader.text).git_blob_sha1==="4e2bf96be8d4f8c3e11bfc23b455e269a67594fb");
for(const api of T.exact_supplier_api_headers){const origin=api.name==="exists_first_hit_canonical_of_not_conjecture"?I.firsthit:I.foundation;ck(api.name+" exact defining header",flat(origin.body).includes(flat(api.header))&&origin.pin.git_blob_sha1===api.origin.git_blob_sha1);}
ck("canonical-column helper is an exact zero-credit copy",source.includes(T.canonical_copy.text)&&I.canonical_copy.body.includes(T.canonical_copy.text));
const calls=["physical_successor origin W L dP P U","physical_successor (origin+1) L L dU U T","physical_successor (origin+2) L L dT T R","physical_successor (origin+3) L L dR R Q","physical_successor (origin+4) L (L+1) dQ Q B","physical_successor (origin+5) (L+1) (L+1) dB B C","physical_successor (origin+6) (L+1) (L+1) dC C D"];
ck("seven SAME numeric successor joins once and ordered",calls.every(x=>source.split(x).length===2)&&calls.every((x,i)=>!i||source.indexOf(calls[i-1])<source.indexOf(x)));
ck("two exact flat earlier-palindrome API uses",source.includes("represented_flat_palindrome_iff (origin+5) (L+1)\n    dB B canB rowB hcB")&&source.includes("represented_flat_palindrome_iff (origin+6) (L+1)\n    dC C canC rowC hcC"));
ck("final small D produces origin+8 palindrome",source.includes("represented_low_palindrome (origin+7) (L+1)\n    dD D canD rowD hsmall"));
ck("selected first-hit supplier used once",(source.match(/FirstHitReduction\.exists_first_hit_canonical_of_not_conjecture hnot/g)||[]).length===1);
ck("selected first-hit width and complete row joined",source.includes("have sameWidth : N=L+1")&&source.includes("same_canonical_columns (orbit 196 t) d dD (L+1)")&&source.includes("(rowD j hj)"));
ck("two high witnesses separately quantified",R.defFrom(source,"EarlierHighWitnesses").raw.body.includes("(∃ b, b<L+1 ∧ 10≤B b) ∧\n  (∃ c, c<L+1 ∧ 10≤C c)"));
ck("only two fixed imports",eq(source.match(/^import .*$/gm),["import HeadTenTransientReflectedCarries","import P196.Direct196Nongrowth.FirstHitReduction"]));
ck("exact source six-query inventory",eq(source.match(/^#(?:check|print axioms).*$/gm),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
ck("exact literal six-query inventory",eq(audit.match(/^#(?:check|print axioms).*$/gm),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
ck("no proof admission or linter weakening",!(/\b(?:sorry|admit|native_decide)\b|^\s*axiom\b|set_option\s+linter/m.test(R.strip(source+"\n"+audit))));
const headAdmission=JSON.parse(I.head_admission.body),firstAcceptance=JSON.parse(I.firsthit_acceptance.body);
ck("HeadTen actual source/full audit bindings",eq(headAdmission.source_binding,I.head.pin)&&eq(headAdmission.current_full_audit_binding,I.head_audit.pin)&&headAdmission.status==="THREE_PASS_COMPONENT");
const firstRow=firstAcceptance.modules.find(x=>x.module==="P196.Direct196Nongrowth.FirstHitReduction");
ck("accepted first-hit source and three-gate status",firstRow?.source_bytes===I.firsthit.pin.bytes&&firstRow?.source_sha256===I.firsthit.pin.sha256&&firstRow?.status==="COMPILED_OFFICIAL_SAME_OBJECT_KERNEL_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_PASSED");
ck("earlier-high principle remains prior work",I.profile.body.includes("theorem earlier_high_coefficient")&&I.profile.body.includes("theorem ProfiledRun.earlier_high"));
const desc=JSON.parse(I.descriptor.body),rb=JSON.parse(I.readback.body),carrier=JSON.parse(I.carrier.body),index=JSON.parse(I.index.body);
for(const[k,field]of[["source","source"],["audit","full_audit"],["author","main"],["carrier","own_carrier"],["index","bounded_origin_index"],["readback","whole_readback"]])ck("descriptor "+field+" current binding",eq(desc[field],I[k].pin));
for(const f of carrier.files){const p=H(f.text),i=index.own.find(x=>x.path===f.path),r=rb.own.find(x=>x.path===f.path);ck(f.path+" full body and metadata joins",p.bytes===f.bytes&&p.sha256===f.sha256&&p.git_blob_sha1===f.git_blob_sha1&&i?.git_blob_sha1===p.git_blob_sha1&&r?.git_blob_sha1===p.git_blob_sha1);}
ck("eight unique own bodies",carrier.files.length===8&&new Set(carrier.files.map(x=>x.path)).size===8);
ck("two-template supplement source/audit bindings",eq(S.source,I.source.pin)&&eq(S.full_audit,I.audit.pin)&&eq(S.preserved_type_inputs,I.types.pin));
ck("two-template accepted literal and admission bindings",eq(S.literal_authority.pin,I.head_audit.pin)&&eq(S.actual_admission,I.head_admission.pin));
for(const g of S.literal_authority.groups)ck(g.name+" supplement complete literal input matches",flat(parentLit.groups.find(x=>x.name===g.name).type)===flat(g.type));
return out;
}