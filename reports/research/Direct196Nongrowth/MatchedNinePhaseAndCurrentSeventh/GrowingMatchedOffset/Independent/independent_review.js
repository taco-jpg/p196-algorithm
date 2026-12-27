"use strict";
const {H,U}=new Function(input.engine+"return {H,U};")();
const {sig,body,args}=new Function("U",input.parser+"return {sig,body,args};")(U);
const compact=s=>s.replace(/\s+/g,"");
const checks=[];function ck(name,passed,evidence=null){checks.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);}
const packet=JSON.parse(input.packet_raw),files=packet.files,authorInput=JSON.parse(files["AUTHOR_INPUTS.json"]);
const s=input.source_raw,a=input.audit_raw,h=input.helper_supplier_raw,f=input.foundation_raw;
for(const[name,raw]of Object.entries({packet:input.packet_raw,source:s,audit:a,supplier:h,foundation:f}))ck("Exact complete independent input "+name,["bytes","sha256","git_blob"].every(k=>H.textPin(raw)[k]===input.expected[name][k]),input.expected[name]);
ck("Exact assigned packet identity",H.textPin(input.packet_raw).git_blob==="8710a172e91be775a54f97872ec800e7756bb73d");
ck("Exact assigned public source identity",H.textPin(s).git_blob==="915632d984e9d9d1b0cc9ec3d93acb56a58064be");
ck("Exact assigned literal audit identity",H.textPin(a).git_blob==="b57ccd0e951d94b81f54a3615927a7287d510d2b");
ck("Exact supplied helper source identity",H.textPin(h).git_blob==="d1675dc3e4ebb25c33a0801a6cc9fb9573f465e7");
ck("Exact existing Foundation source identity",H.textPin(f).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ck("Packet has complete eight text members",Object.keys(files).length===8&&Object.keys(packet.file_pins).length===8);
for(const[name,raw]of Object.entries(files))ck("Complete packet member "+name,typeof raw==="string"&&["bytes","sha256","git_blob"].every(k=>H.textPin(raw)[k]===packet.file_pins[name][k]),packet.file_pins[name]);
ck("Standalone source matches embedded complete source",s===files["GrowingMatchedOffset.lean.txt"]);
ck("Standalone audit matches embedded complete audit",a===files["ImportedAudit.lean.txt"]);
ck("Author input retains exact supplier without retelling",authorInput.bodies.accepted_fourteen===h);
ck("Author input retains exact Foundation",authorInput.bodies.foundation===f);
const mod="P196.Direct196Nongrowth.GrowingMatchedOffset",name="physical_matched_growing_offset",full=mod+"."+name;
const d=sig(s,name),ad=sig(a,"","example"),pr=body(s,name),md=JSON.parse(files["ENDPOINTS.json"]);
const expectedNames=["q","L","i","base","c","h","hq","hRoom","hGrow","hPrevious","hLow","hBackPrevious","hNext","hOffset"];
ck("Public full14 exact ordered arguments",JSON.stringify(d.names)===JSON.stringify(expectedNames),d.names);
ck("Complete literal audit has same14 arguments",JSON.stringify(ad.names)===JSON.stringify(d.names));
ck("Complete literal binder groups match",JSON.stringify(ad.groups.map(compact))===JSON.stringify(d.groups.map(compact)));
ck("Complete literal conclusion matches",compact(ad.returnType)===compact(d.returnType));
const expectedDomains={
 q:"Nat → Nat",L:"Nat",i:"Nat",base:"Nat",c:"Nat",h:"Nat",
 hq:"Admissible L q",hRoom:"0<i ∧ i<L",hGrow:"carry q L=1",
 hPrevious:"q (i-1)=base+9*h",hLow:"carry q i=h",
 hBackPrevious:"backCarry q L (i-1)=h",hNext:"nextColumns q L i=base+c",hOffset:"1≤c ∧ c≤8"
};
const domains={};for(const g of d.groups){const c=g.indexOf(":");for(const n of g.slice(1,c).trim().split(/\s+/))domains[n]=g.slice(c+1,-1).trim();}
for(const n of expectedNames)ck("Exact full14 domain "+n,compact(domains[n])===compact(expectedDomains[n]),domains[n]);
ck("Exact actual carry conclusion",compact(d.returnType)==="qi=c+9*backCarryqLi∧carryq(i+1)=backCarryqLi");
ck("No new base bound or extra future room",d.names.length===14&&!d.binderText.includes("i+1<L")&&!d.binderText.includes("base≤"));
ck("No actual-orbit or recurrence claim",!/\borbit\b|∀|∃/.test(d.returnType));
ck("Foundation-only literal import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
ck("Audit imports only the target",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(["import "+mod]));
ck("One public theorem and three private helpers",(s.match(/^theorem /gm)||[]).length===1&&(s.match(/^private theorem /gm)||[]).length===3);
ck("Correct lexical carry scope",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&a.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("Unchanged source/audit option "+opt,s.includes("set_option "+opt)&&a.includes("set_option "+opt));
ck("Source and audit balanced",U.balanced(s)&&U.balanced(a));
const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
ck("No admission or proof placeholders",!/\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b/.test(clean));
ck("No unavailable by_contra shorthand",!/\bby_contra\b/.test(clean));
ck("Source requests current public axioms",s.includes("#print axioms "+name));
ck("Literal audit requests full public axioms",a.includes("#print axioms "+full));
ck("Full14 audit application exact",compact(body(a,"","example"))===compact("by exact "+full+" "+expectedNames.join(" ")));
ck("Metadata exact module and endpoint",md.module===mod&&md.endpoint===full&&md.arity===14);
ck("Metadata exact ordered arguments",JSON.stringify(md.arguments)===JSON.stringify(d.names));
ck("Metadata complete public statement",compact(md.complete_header)===compact(d.header));
ck("Metadata source and audit whole pins",md.source.git_blob===H.textPin(s).git_blob&&md.audit.git_blob===H.textPin(a).git_blob);
ck("Metadata helper supplier exact",md.literal_private_helper_origin.accepted_source===H.textPin(h).git_blob);
const helperPins={};for(const n of ["back_equation","growth_identity","incoming_a_base"]){const raw=U.decl(s,n);helperPins[n]=H.textPin(raw);ck("Entire literal supplier helper "+n,raw===U.decl(h,n),helperPins[n]);}
const gs=sig(s,"growth_identity"),bs=sig(s,"back_equation"),scalar=sig(s,"incoming_a_base");
ck("Growing helper actual public domain exact",gs.names.length===7&&compact(gs.returnType)==="nextColumnsqNi+10*carryq(N-(i-1))=outputqi+q(i-1)+carryq(N-i)");
ck("Growing helper uses actual overflow Foundation equation",U.decl(s,"growth_identity").includes("next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg"));
ck("Growing helper normalizes the precise reflected index",U.decl(s,"growth_identity").includes("have hind : N-i+1 = N-(i-1) := by omega")&&U.decl(s,"growth_identity").includes("rw [hind] at he"));
ck("Back helper uses symmetry in exact Foundation transition",U.decl(s,"back_equation").includes("(folded_carry_transition q L i hi hq.2.2.2.1).2"));
ck("Back helper exact predecessor association",U.decl(s,"back_equation").includes("have hind : L-1-i = L-(i+1) := by omega"));
ck("Public growth application supplies actual interior bounds",pr.includes("growth_identity q L i hq hGrow hRoom.1 hRoom.2"));
ck("Growth rewrite is definitional backCarry conversion",pr.includes("change nextColumns q L i+10*backCarry q L (i-1)=\n    output q i+q (i-1)+backCarry q L i at hGrowth"));
ck("Previous coefficient and matched reflected cut both rewritten",pr.includes("rw [hNext,hPrevious,hBackPrevious] at hGrowth"));
ck("Ordinary current column equation uses same q and i",pr.includes("have hColumn := column_equation q i\n  rw [hLow] at hColumn"));
ck("Required scalar balance is internally proved",pr.includes("have hBalance : q i+backCarry q L i=c+10*carry q (i+1) := by omega"));
ck("Actual reflected recurrence is rewritten definitionally",pr.includes("have hBack := back_equation q L i hq hRoom.2")&&pr.includes("change backCarry q L i=(q i+backCarry q L (i+1))/10 at hBack"));
ck("Actual lower recurrence is definitional",pr.includes("have hLowRec : carry q (i+1)=(q i+carry q i)/10 := rfl"));
ck("Lower carry bound uses original width and i<L",pr.includes("carry_bounded q L hq.2.2.1 i (Nat.le_of_lt hRoom.2)"));
ck("Inner reflected carry bound uses actual L-(i+1)",pr.includes("carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le _ _)"));
const fd=sig(f,"carry_bounded");
ck("Foundation carry bound returns all indices through L",fd.names.length===3&&compact(fd.returnType)==="∀i,i≤L→carryqi≤1");
ck("Foundation low carry recurrence agrees definitionally",compact(U.decl(f,"carry")).includes("|i+1=>(qi+carryqi)/10"));
ck("Foundation reflected carry definition exact",compact(U.decl(f,"backCarry")).includes(":=carryq(L-i)"));
ck("Foundation current column equation exact",compact(sig(f,"column_equation").returnType)==="outputqi+10*carryq(i+1)=qi+carryqi");
ck("Admissibility supplies actual coefficient bound and symmetry",compact(U.decl(f,"Admissible")).includes("(∀i,i<L→qi≤18)∧(∀i,i<L→qi=q(L-1-i))"));
const c=input.certificate,e=c.equations,w=c.target.weights;
const coeff=c.variables.map((_,j)=>e.reduce((n,x,k)=>n+w[k]*x.coeff[j],0)),rhs=e.reduce((n,x,k)=>n+w[k]*x.rhs,0);
ck("Independent exact linear cancellation certificate",JSON.stringify(coeff)===JSON.stringify(c.target.coeff)&&rhs===c.target.rhs,{variables:c.variables,coeff,rhs});
ck("Cancellation removes unrestricted base and old matched carry",coeff[0]===0&&coeff[2]===0);
ck("Cancellation removes output and retains actual two carries",coeff[3]===0&&coeff[4]===1&&coeff[6]===-10);
ck("Cancellation target exactly matches supplied balance",JSON.stringify(coeff)===JSON.stringify([0,-1,0,0,1,1,-10]));
const tag="exact incoming_a_base",at=pr.indexOf(tag),calls=args(pr.slice(at+tag.length).trim());
const expectedCall=["(q i)","(carry q i)","(backCarry q L (i+1))","(backCarry q L i)","(carry q (i+1))","c","(hq.2.2.1 i hRoom.2)","hLowBit","hInnerBit","hOffset.1","hOffset.2","hBack","hLowRec","hBalance"];
ck("One complete exact scalar helper application",U.count(pr,tag)===1&&calls.length===14&&scalar.names.length===14);
const map={};for(let j=0;j<14;j++){map[scalar.names[j]]=calls[j];ck("Scalar helper actual argument "+(j+1)+" "+scalar.names[j],compact(calls[j])===compact(expectedCall[j]),{parameter:scalar.names[j],argument:calls[j]});}
ck("Scalar conclusion becomes exact requested actual conclusion",compact(U.replaceNames(scalar.returnType,{a:"q i",alpha:"carry q i",delta:"backCarry q L (i+1)",back:"backCarry q L i",lowNext:"carry q (i+1)",c:"c"}))===compact(d.returnType));
const scalarDomains={};for(const g of scalar.groups){const k=g.indexOf(":");for(const n of g.slice(1,k).trim().split(/\s+/))scalarDomains[n]=g.slice(k+1,-1).trim();}
const expectedScalar={
ha:"(q i)≤18",hAlpha:"(carry q i)≤1",hDelta:"(backCarry q L (i+1))≤1",hC0:"1≤c",hC8:"c≤8",
hBack:"(backCarry q L i)=((q i)+(backCarry q L (i+1)))/10",
hLow:"(carry q (i+1))=((q i)+(carry q i))/10",
hBalance:"(q i)+(backCarry q L i)=c+10*(carry q (i+1))"};
for(const[n,target]of Object.entries(expectedScalar))ck("Instantiated scalar premise "+n,compact(U.replaceNames(scalarDomains[n],map))===compact(target),U.replaceNames(scalarDomains[n],map));
const rebuilt=authorInput.prelude+["back_equation","growth_identity","incoming_a_base"].map(n=>U.decl(h,n)).join("\n")+"\n"+authorInput.theorem+"#print axioms "+name+"\nend "+mod+"\n";
ck("Complete source construction independently recovered",rebuilt===s);
const ar=JSON.parse(files["AUTHOR_REPORT.json"]),rep=JSON.parse(files["REPRODUCTION.json"]);
ck("Original author result recorded separately",ar.checks===36&&ar.findings_count===11&&packet.author.executions===2);
ck("Author scalar corroboration not reexecuted",input.limits.author_scalar_corroboration_not_reexecuted===true&&ar.scalar_transport_states===608);
ck("Original author code and input exact reproduction pins",H.textPin(files["AUTHOR_CHECKER.js"]).git_blob===rep.program.git_blob&&H.textPin(files["AUTHOR_INPUTS.json"]).git_blob===rep.complete_inputs.git_blob);
ck("Original author whole report exact pin",H.textPin(files["AUTHOR_REPORT.json"]).git_blob===rep.expected_report.git_blob);
ck("Source-only label remains explicit",packet.status==="SOURCE_ONLY_UNCOMPILED"&&md.status==="SOURCE_ONLY_UNCOMPILED"&&packet.native===false);
const findings=[
 {topic:"full14",finding:"The complete public domain and literal audit agree; the actual interior index is explicit as 0<i and i<L."},
 {topic:"same row",finding:"The prior coefficient, lower carry, prior reflected carry and actual nextColumns output all use one q/L/i frame."},
 {topic:"matched cut",finding:"Matching to h is supplied twice as explicit premises; it is not inferred from the shape base+9h."},
 {topic:"growing transport",finding:"The literal growth helper plus current column equation cancel base, the old matched h and the current output, yielding exactly q_i+back_i=c+10*low_next."},
 {topic:"algebra",finding:"An independent symbolic linear-combination certificate validates that cancellation without classifying any scalar rows."},
 {topic:"scalar reuse",finding:"All three helper declarations and proof bodies are exact copies of d1675dc3; incoming_a_base is reused without reclassification."},
 {topic:"actual recurrences",finding:"The lower recurrence is definitional and the reflected recurrence follows the actual symmetry/transition at i; no independent free carry is introduced."},
 {topic:"bounds",finding:"Admissibility yields q_i<=18 and carry bounds at both actual indices. Nat.sub_le handles the inner reflected index, including the final interior position."},
 {topic:"offset scope",finding:"Only regular offsets1..8 are claimed. The zero/nine boundaries remain outside this theorem."},
 {topic:"base scope",finding:"No new range on base is assumed; it cancels algebraically. Constraints implicit in the actual previous coefficient remain intact."},
 {topic:"complete application",finding:"All14 scalar-helper arguments are mapped to the exact actual quantities, bounds, recurrences and derived balance."},
 {topic:"audit",finding:"The full explicit14-argument example and fully qualified axiom query retain the complete conclusion, with no named opaque result predicate."},
 {topic:"elaboration readiness",finding:"Definitions, lexical namespaces, Nat index equalities and Foundation interfaces match the supplied code; no concrete new static blocker is found."},
 {topic:"limitations",finding:"This is one conditional growing offset point. It does not establish a recurrence, a global realization or an actual196 occurrence."},
 {topic:"execution",finding:"No host, Lean/native, original-provider, candidate or ref action occurred. Native verification remains pending."}
];
return {schema:"p196-independent-growing-matched-offset-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"Support",passed:checks.length,findings,checks,
 module:mod,endpoint:full,arguments:d.names,complete_public_header:d.header,complete_literal_audit:ad.header,
 source:H.textPin(s),audit:H.textPin(a),packet:H.textPin(input.packet_raw),helper_supplier:H.textPin(h),helpers:helperPins,
 scalar_parameter_map:scalar.names.map(n=>({parameter:n,argument:map[n],type:scalarDomains[n],instantiated_type:U.replaceNames(scalarDomains[n],map)})),
 linear_certificate:input.certificate,
 reviewer_pre_execution_history:{initial_program:"3d95ee377ea2dced3ef0ea8141a0fde98b3620ae",change:"Use unwrapped atomic application terms when comparing the instantiated scalar return with the literal public return; all14 exact call arguments remain separately checked.",failed_review_executions:0,source_changed:false},
 author_context:{checks:36,findings:11,corroboration_states:608,reexecuted:false},
 qualification:{source_unchanged:true,audit_unchanged:true,scalar_helper_not_reclassified:true,native:0,host:0,provider_original:0,ref:0,independent_new_source_review_only:true}};
