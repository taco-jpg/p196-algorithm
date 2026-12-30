function reviewSelectedSeedLiteral(I){
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const checks=[],bindings=[];
function ck(category,name,pass,evidence){const x={category,name,pass:!!pass};if(evidence!==undefined)x.evidence=evidence;checks.push(x);if(!pass)throw Error(category+":"+name);}
const ws=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function peel(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let depth=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;if(depth===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function split(s,token){s=peel(s);const stack=[],out=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};let start=0;for(let i=0;i<s.length;i++){const c=s[i];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==close[c])throw Error("expression mismatch");}else if(!stack.length&&s.startsWith(token,i)){out.push(s.slice(start,i).trim());start=i+token.length;i+=token.length-1;}}if(stack.length)throw Error("expression unfinished");out.push(s.slice(start).trim());return out;}
function atom(s){return ws(peel(s));}
function normalType(s){s=peel(s);for(const op of ["↔","→","∧","∨","≤","<","="]){const parts=split(s,op);if(parts.length>1)return [op,...parts.map(normalType)];}return ws(s);}
function same(a,b){return eq(normalType(a),normalType(b));}
function sub(s,E){return s.replace(/[A-Za-z_][A-Za-z0-9_]*/g,x=>Object.hasOwn(E,x)?E[x]:x);}
function decl(s,name,kind){const re=new RegExp("^"+kind+"\\s+"+name+"\\b","m"),m=re.exec(s);if(!m)throw Error("declaration "+name);let tail=s.slice(m.index),next=/\n(?:private\s+)?(?:theorem|def|abbrev|structure|namespace|end)\s|\n#print/.exec(tail);return (next?tail.slice(0,next.index):tail).trimEnd();}
function db(s,name,kind="def"){const d=decl(s,name,kind),at=d.indexOf(":=");if(at<0)throw Error("definition body");return d.slice(at+2).replace(/\/--[\s\S]*?-\//g,"").trim();}
function proof(s,name){const d=U.decl(s,name),at=d.indexOf(":= by");if(at<0)throw Error("proof body");return d.slice(at+5).replace(/\/--[\s\S]*?-\//g,"").trim();}
function binderTypes(sig){const out=[];for(const g of sig.groups){const s=g.slice(1,-1),j=s.indexOf(":");if(j<0)throw Error("binder");for(const n of s.slice(0,j).trim().split(/\s+/))out.push({name:n,type:s.slice(j+1).trim()});}return out;}
function argsAfter(raw,callee,n,occ=0){let start=-1,from=0;for(let k=0;k<=occ;k++){start=raw.indexOf(callee,from);if(start<0)throw Error("missing call "+callee);from=start+callee.length;}let p=from;const out=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};for(let k=0;k<n;k++){while(/\s/.test(raw[p]||""))p++;const at=p;if("([{⟨".includes(raw[p]||"\0")){const st=[raw[p++]];while(st.length&&p<raw.length){const c=raw[p++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==close[c])throw Error("call balanced");}if(st.length)throw Error("call unfinished");}else while(p<raw.length&&!/\s/.test(raw[p])&&!")]}⟩".includes(raw[p]))p++;if(at===p)throw Error("empty operand");out.push(raw.slice(at,p));}return out;}
function normalizeOrbit(s){return s.replaceAll("Lychrel196.orbit","orbit");}
function typed(name,actual,expected){ck("types",name,same(normalizeOrbit(actual),normalizeOrbit(expected)),{actual_type:actual,expected_type:expected});bindings.push({name,actual_type:actual,expected_type:expected});}
function conjunction(s){return split(s,"∧").flatMap(x=>{const a=split(x,"∧");return a.length>1?conjunction(x):[peel(x)];});}

try {
 const B=I.bodies,S=B.source.raw,A=B.audit.raw,P=B.binding_source.raw,O=B.specification.raw,M=JSON.parse(B.metadata.raw),L=JSON.parse(B.ledger.raw);
 for(const[n,x]of Object.entries(B))ck("custody",n,eq(H.textPin(x.raw),x.pin));
 for(const x of I.foundation_apis)ck("foundation_api",x.name+".extract_pin",eq(H.textPin(x.raw),x.pin)&&x.source_pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&x.whole_source_read_before_extraction===true&&x.fragment_blob_uploaded===false);
 ck("foundation_api","canonical_header",same(I.canonical_header.raw,"def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :="));
 const canonApi=I.foundation_apis.find(x=>x.name==="canonical_exists"),positiveApi=I.foundation_apis.find(x=>x.name==="orbit_positive");
 ck("foundation_api","canonical_exact_full2",U.signature(canonApi.raw,"canonical_exists").names.length===2&&same(canonApi.signature.source_type,"(n : Nat) (hn : 0 < n) : ∃ d L, Canonical n d L"));
 ck("foundation_api","positive_exact_full3",U.signature(positiveApi.raw,"orbit_positive").names.length===3&&same(positiveApi.signature.source_type,"(n : Nat) (hn : 0<n) (k : Nat) : 0<Lychrel196.orbit n k"));
 ck("foundation_api","opened_namespace",S.includes("open Lychrel196 DecimalDigits FoldedDecimal")&&S.includes("open Audit295.Original24GlobalInterface")&&canonApi.namespace==="DecimalDigits"&&positiveApi.namespace==="DecimalDigits");
 ck("imports","one_exact_dependency",eq(Array.from(S.matchAll(/^import\s+(\S+)/gm),m=>m[1]),["P196.Direct196Nongrowth.SelectedSeedReturnBinding"]));
 ck("imports","specification_literal_in_dependency",P.includes(O));
 ck("scope","exact_two_definitions",eq(Array.from(S.matchAll(/^def\s+(\w+)/gm),m=>m[1]),["LiteralSelectedPrefix","LiteralPrefixSupplierObligation"]));
 ck("scope","exact_two_publics",eq(Array.from(S.matchAll(/^theorem\s+(\w+)/gm),m=>m[1]),["seed_selected_iff_literal_prefix","universal_seed_supplier_iff_literal_prefix"]));
 ck("scope","no_trust_bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/#print axioms[^\n]*/g,"")));
 const record=decl(O,"Original24Inputs","structure"),where=record.indexOf("where"),tail=record.slice(where+5),matches=Array.from(tail.matchAll(/^  ([A-Za-z][A-Za-z0-9_]*)\s*:\s*/gm));
 const fields=matches.map((m,n)=>({name:m[1],type:tail.slice(m.index+m[0].length,n+1<matches.length?matches[n+1].index:tail.length).trim()}));
 ck("record","exact23",fields.length===23&&eq(fields.map(x=>x.name),["c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]));
 ck("record","ledger_exact",eq(fields.map(x=>x.name),L.exactRecordFields));
 ck("record","Digits_is_Nat_function",same(db(O,"Digits","abbrev"),"Nat → Nat"));
 const seedBody=db(O,"SeedSelected");
 ck("definitions","seed_Nonempty_exact_tau",same(seedBody,"Nonempty (Original24Inputs (T - 6))"));
 const literalBody=db(S,"LiteralSelectedPrefix"),litSplit=split(literalBody,",");
 ck("definitions","one_existential_prefix",litSplit.length===2&&same(litSplit[0],"∃ (d : Digits) (L r : Nat)"));
 const literalFacts=conjunction(litSplit[1]);
 const expectedLiteral=["Canonical (orbit 196 (T - 6)) d L","6 ≤ L","5 ≤ r","r ≤ 8","[columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]=[1,7,15,11,r]"];
 ck("definitions","all_five_exact_facts",literalFacts.length===5);
 literalFacts.forEach((x,n)=>typed("literal.fact"+n,x,expectedLiteral[n]));
 const first=U.signature(S,"seed_selected_iff_literal_prefix"),second=U.signature(S,"universal_seed_supplier_iff_literal_prefix");
 ck("public","full1",eq(first.names,["T"])&&same(first.source_type,"(T : Nat) : SeedSelected T ↔ LiteralSelectedPrefix T"));
 ck("public","full0",second.names.length===0&&same(second.returnType,"UniversalSeedSupplierObligation ↔ LiteralPrefixSupplierObligation"));
 const firstProof=proof(S,"seed_selected_iff_literal_prefix"),cut=firstProof.indexOf("  · intro hp");
 ck("proof","two_directions",firstProof.startsWith("constructor\n  · intro hs")&&cut>0);
 const forward=firstProof.slice(0,cut),reverse=firstProof.slice(cut);
 ck("forward","Nonempty_elimination",forward.includes("rcases hs with ⟨q⟩"));
 const tuple=/exact\s+⟨([^⟩]+)⟩/.exec(forward),terms=tuple?split(tuple[1],","):[];
 ck("forward","all8_witness_operands",eq(terms,["q.d","q.L","q.r","q.hd","q.hL","q.hr0","q.hr1","q.hcurrent"]));
 const fieldMap=Object.fromEntries(fields.map(x=>[x.name,x.type]));
 const qSub={tau:"(T - 6)",...Object.fromEntries(fields.filter(x=>!x.name.startsWith("h")).map(x=>[x.name,"q."+x.name]))};
 for(let n=0;n<terms.length;n++){
  const field=terms[n].slice(2),actual=sub(fieldMap[field],qSub),expected=n===0?"Digits":n<3?"Nat":sub(literalFacts[n-3],{d:"q.d",L:"q.L",r:"q.r"});
  typed("forward."+field,actual,expected);
 }
 ck("reverse","all8_existential_inlets",reverse.includes("rcases hp with ⟨d,L,r,hd,hL,hr0,hr1,hcurrent⟩"));
 const env={T:"Nat",d:"Digits",L:"Nat",r:"Nat",hd:literalFacts[0],hL:literalFacts[1],hr0:literalFacts[2],hr1:literalFacts[3],hcurrent:literalFacts[4]};
 const canonicalLedger=[];
 for(let n=0;n<5;n++){
  const[row,width,hyp,offset]=[["c","C","hc",5],["b","B","hb",4],["f","U","hf",3],["a","V","ha",2],["e","W","he",1]][n];
  const time="((T - 6) - "+offset+")",number="(orbit 196 "+time+")";
  ck("reverse","literal_time."+offset,reverse.includes("obtain ⟨"+row+","+width+","+hyp+"⟩ := canonical_exists"));
  const ca=argsAfter(reverse,"canonical_exists",2,n),po=argsAfter(ca[1],"orbit_positive",3);
  ck("canonical","exact_number."+offset,same(ca[0],number));
  ck("positive","initial196."+offset,po[0]==="196"&&po[1]==="(by decide)"&&same(po[2],time));
  typed("positive."+offset+".n","Nat","Nat");
  typed("positive."+offset+".hn","0<196",sub("0<n",{n:po[0]}));
  typed("positive."+offset+".k","Nat","Nat");
  ck("positive","decide196."+offset,BigInt(po[0])>0n);
  const positivity=sub(positiveApi.signature.returnType,{n:po[0],k:po[2]});
  typed("canonical."+offset+".n","Nat","Nat");
  typed("canonical."+offset+".hn",positivity,sub("0<n",{n:ca[0]}));
  ck("time","no_subtraction_rewrite."+offset,same(po[2],time)&&!po[2].includes("T-"+(6+offset)));
  env[row]="Digits";env[width]="Nat";
  env[hyp]="Canonical "+number+" "+row+" "+width;
  typed("record.canonical."+hyp,env[hyp],sub(fieldMap[hyp],{tau:"(T - 6)"}));
  canonicalLedger.push({row,width,hyp,offset,time,canonical_arguments:ca,positive_arguments:po,constructed_type:env[hyp]});
 }
 const recordMatch=/exact\s+⟨\{([\s\S]*?)\}⟩/.exec(reverse),assignments=recordMatch?split(recordMatch[1],",").map(x=>{const z=x.split(":=");if(z.length!==2)throw Error("record assignment");return{name:z[0].trim(),term:z[1].trim()};}):[];
 ck("record_construction","all23_once",assignments.length===23&&eq(assignments.map(x=>x.name),fields.map(x=>x.name))&&new Set(assignments.map(x=>x.name)).size===23);
 for(const a of assignments){ck("record_construction",a.name+".same_witness",a.name===a.term);typed("record."+a.name,env[a.term],sub(fieldMap[a.name],{tau:"(T - 6)"}));}
 ck("reverse","only_five_canonical_calls",(reverse.match(/\bcanonical_exists\b/g)||[]).length===5&&(reverse.match(/\borbit_positive\b/g)||[]).length===5);
 ck("reverse","no_additional_clock_guard",(reverse.match(/\b(?:hCommon|hK3|SameReturnMap|FutureGuardEntry|carry|Palindrome)\b/g)||[]).length===0);

 const oldObligation=db(O,"UniversalSeedSupplierObligation"),newObligation=db(S,"LiteralPrefixSupplierObligation");
 ck("universal","identical_domain_and_target_replacement",same(oldObligation.replace(/\bSeedSelected\b/g,"LiteralSelectedPrefix"),newObligation));
 const oldParts=split(oldObligation,","),newParts=split(newObligation,",");
 ck("universal","same_forall_groups",oldParts.length===2&&newParts.length===2&&same(oldParts[0],newParts[0]));
 const groups=Array.from(oldParts[0].matchAll(/\(([^():]+):([^()]+)\)/g)),dataBinders=groups.flatMap(g=>g[1].trim().split(/\s+/).map(n=>({name:n,type:g[2].trim()})));
 ck("universal","all6_data_binders",eq(dataBinders,[{name:"T",type:"Nat"},{name:"ell",type:"Nat"},{name:"W",type:"Nat"},{name:"D",type:"Digits"},{name:"E",type:"Digits"},{name:"G",type:"Digits"}]));
 const oldArrow=split(oldParts[1],"→"),newArrow=split(newParts[1],"→");
 ck("universal","same_common_and_K3",oldArrow.length===3&&newArrow.length===3&&same(oldArrow[0],"CommonFrame T ell D")&&same(oldArrow[1],"K3NotNine T ell W D E G")&&same(oldArrow[0],newArrow[0])&&same(oldArrow[1],newArrow[1]));
 const universalProof=proof(S,"universal_seed_supplier_iff_literal_prefix"),ms=Array.from(universalProof.matchAll(/^  · /gm)),directionLedger=[];
 ck("universal","two_exact_directions",universalProof.startsWith("constructor")&&ms.length===2);
 for(let n=0;n<2;n++){
  const text=universalProof.slice(ms[n].index+ms[n][0].length,n+1<ms.length?ms[n+1].index:universalProof.length).trim(),direction=n===0?"mp":"mpr",domain=n===0?oldArrow:newArrow,target=n===0?newArrow[2]:oldArrow[2];
  ck("universal","all8_introductions."+n,text.startsWith("intro h T ell W D E G hCommon hK3"));
  const app=/\(h ([^)]+)\)/.exec(text),args=app?app[1].trim().split(/\s+/):[];
  ck("universal","all8_same_operands."+n,eq(args,["T","ell","W","D","E","G","hCommon","hK3"]));
  const E=Object.fromEntries(dataBinders.map(x=>[x.name,x.type]));E.hCommon=domain[0];E.hK3=domain[1];
  for(let k=0;k<8;k++)typed("universal."+n+".arg"+k,E[args[k]],k<6?dataBinders[k].type:domain[k-6]);
  ck("universal","pointwise_specialization."+n,text.includes("(seed_selected_iff_literal_prefix T)."+direction));
  typed("universal."+n+".pointwise_T","Nat",binderTypes(first)[0].type);
  const sides=split(first.returnType,"↔");
  typed("universal."+n+".iff_inlet",domain[2],sides[n===0?0:1]);
  typed("universal."+n+".iff_output",target,sides[n===0?1:0]);
  directionLedger.push({direction,operands:args,inlet:domain[2],result:target});
 }
 const pubnames=["seed_selected_iff_literal_prefix","universal_seed_supplier_iff_literal_prefix"],examples=Array.from(A.matchAll(/^example\b/gm)),auditLedger=[];
 ck("audit","two_examples",examples.length===2);
 ck("audit","one_exact_import",A.startsWith("import P196.Direct196Nongrowth.SelectedSeedLiteralPrefix\n"));
 for(let n=0;n<2;n++){
  const raw=A.slice(examples[n].index,n+1<examples.length?examples[n+1].index:A.length).replace(/^example/,"theorem review_audit"+n),sig=U.signature(raw,"review_audit"+n),actual=[first,second][n],bodyProof=proof(raw,"review_audit"+n);
  ck("audit","arity."+n,sig.names.length===actual.names.length&&eq(sig.names,actual.names));
  typed("audit."+n+".complete_type",sig.source_type,actual.source_type);
  const qualified="P196.Direct196Nongrowth.SelectedSeedLiteralPrefix."+pubnames[n];
  ck("audit","complete_application."+n,same(bodyProof,"exact "+qualified+(n===0?" T":"")));
  ck("audit","qualified_query."+n,A.includes("#print axioms "+qualified));
  ck("source","local_query."+n,S.includes("#print axioms "+pubnames[n]));
  auditLedger.push({name:pubnames[n],arity:sig.names.length,type:sig.source_type,application:bodyProof});
 }
 const author=JSON.parse(B.author_report.raw),execution=JSON.parse(B.author_execution.raw);
 ck("author_history","exact_firstpair117_69",author.checks===117&&author.typedBindings===69&&author.source.git_blob===B.source.pin.git_blob&&author.audit.git_blob===B.audit.pin.git_blob);
 ck("author_history","one_build_one_comparison",execution.sourceBuilds===1&&execution.authorComparisons===1&&execution.failedComparisons===0&&execution.sourceCorrections===0&&execution.auditCorrections===0);
 ck("author_history","preexecution_parse_history",execution.precomparisonHistory.checkerSaveAttempts===2&&execution.precomparisonHistory.firstAttempt.includes("no tool body executed"));
 ck("qualifications","neither_obligation_proved",M.qualifications.universalSeedProved===false&&M.qualifications.literalPrefixProved===false&&author.qualifications.universalSeedProved===false);
 ck("qualifications","inherited_native_unbound",M.qualifications.dependencyNativeUnbound===true&&M.qualifications.native===0);
 ck("qualifications","no_actual_edit",M.qualifications.actual24Mutated===false&&I.actual24_edit===false);
 ck("scope","old_proofs_and_builder_not_replayed",I.old_suite_replay===false&&I.author_builder_replay===false&&I.native===null&&I.host===null&&I.activation===null);
 const findings=[
 {id:1,topic:"Exact source",result:"The frozen first source/audit pair is unchanged; this review covers only its two definitions and full1/full0 equivalences."},
 {id:2,topic:"Inherited specification",result:"The complete Original295 specification is literal inside the imported SelectedSeedReturnBinding source. All23 Original24Inputs fields remain available with their original dependent types."},
 {id:3,topic:"Selected seed domain",result:"SeedSelected T unfolds to Nonempty(Original24Inputs(T-6)); no clock or global first-hit hypothesis is part of this definition."},
 {id:4,topic:"Literal prefix",result:"The new existential retains canonical orbit196(T-6), width>=6, r between5 and8, and exactly the five coefficients[1,7,15,11,r]."},
 {id:5,topic:"Forward implication",result:"Nonempty elimination returns the existing d/L/r witnesses and all five exact proof fields; no other property is inferred."},
 {id:6,topic:"Canonical existence",result:"Five calls use the established canonical_exists/full2 and orbit_positive/full3 APIs in DecimalDigits. All25 operands use the same literal orbit/time expressions."},
 {id:7,topic:"Time boundary",result:"Times remain ((T-6)-5) through ((T-6)-1) as Nat subtractions. Positivity follows from positive seed196 for every Nat time, including truncated-subtraction cases; no T>=6 assumption is added."},
 {id:8,topic:"Reverse record",result:"All23 fields are supplied exactly once. Existing d/L/r and prefix proofs are retained, and the other five canonical witnesses have precisely the original dependent times and widths."},
 {id:9,topic:"No extra trajectory claim",result:"The construction adds no nongrowth clock, future guard, row equality, selected older history, return map or actual196 occurrence claim."},
 {id:10,topic:"Universal equivalence",result:"Both directions retain T/ell/W/D/E/G, CommonFrame and K3NotNine unchanged and apply the pointwise iff in the correct direction. Neither universal obligation is supplied."},
 {id:11,topic:"Audits",result:"Both complete full1/full0 types and exact imported applications are present, together with two fully qualified axiom queries."},
 {id:12,topic:"Reused dependencies",result:"Foundation theorem statements and original specification definitions are checked against held exact source extracts. Their established proofs and the return-binding theorem are not rerun."},
 {id:13,topic:"History",result:"One source build and one author comparison117/69 remain preserved. The failed checker-save quoting attempt occurred before dispatch; it is not a source or mathematical failure."},
 {id:14,topic:"Qualification",result:"The inherited Drafts/native dependency remains unbound. SOURCE_ONLY_UNCOMPILED does not establish elaboration, kernel replay or admission."},
 {id:15,topic:"Independence",result:"The target is Direct386-authored; this comparison uses an independently constructed field/type/call checker and performs no author checker or builder replay."},
 {id:16,topic:"Global boundary",result:"The missing implication from CommonFrame and K3NotNine to the literal prefix, or a separate treatment of its complement, remains an open obligation."}
 ];
 const category_counts={};for(const c of checks)category_counts[c.category]=(category_counts[c.category]||0)+1;
 return {schema:"p196-selected-seed-literal-prefix-independent-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:I.reviewer,target_author:"Direct386",source:B.source.pin,audit:B.audit.pin,checks:checks.length,findings:findings.length,category_counts,public_arities:[1,0],record_fields:23,canonical_calls:5,canonical_positive_operands:25,universal_operands:16,typed_bindings:bindings.length,complete_types:[first.source_type,second.source_type],field_ledger:fields,canonical_ledger:canonicalLedger,record_assignments:assignments,universal_directions:directionLedger,audit_ledger:auditLedger,bindings,findings_detail:findings,checks_detail:checks,source_corrections:0,audit_corrections:0,old_suite_replay:false,author_builder_replay:false,actual24_edit:false,native:null,host:null,activation:null};
}catch(e){return {schema:"p196-selected-seed-literal-prefix-independent-report-v1",status:"FAIL_REVIEWER_OR_CANDIDATE_UNCLASSIFIED",error:String(e&&e.message||e),checks:checks.length,checks_detail:checks,native:null,host:null,activation:null};}
}
