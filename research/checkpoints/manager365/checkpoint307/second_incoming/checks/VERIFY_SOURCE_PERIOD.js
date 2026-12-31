const H=Function(input.hash)(), ex=Function(input.extractor+";return declaration;")(), parts=Function(input.splitter)(); const checks=[];
const C=(name,pass,detail)=>checks.push({name,pass:Boolean(pass),...(detail===undefined?{}:{detail})}); const compact=s=>s.replace(/\s/g,"");
const sources=Object.fromEntries(input.api.modules.map(m=>[m.identity.git_blob,input.sources[m.component||m.key]]));
for(const m of input.api.modules){const s=input.sources[m.key];C("source_identity_"+m.key,JSON.stringify(H.ident(s))===JSON.stringify(m.identity));C("source_has_no_proof_escape_"+m.key,!/\b(sorry|admit|native_decide)\b|(^|\n)\s*(axiom|opaque)\s|set_option maxHeartbeats\s+0/m.test(s));C("source_options_"+m.key,s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));}
for(const [pin,s] of Object.entries(input.owners))C("owner_identity_"+pin,H.ident(s).git_blob===pin);
const known={...input.owners};for(const m of input.api.modules)known[m.identity.git_blob]=input.sources[m.key];
for(const r of [...input.api.public,...input.api.imported]){
 const s=known[r.owner.git_blob];C("owner_available_"+r.qualified,typeof s==="string");
 C("literal_owner_declaration_"+r.qualified,ex(s,r.kind,r.name)===r.declaration);
 if(r.kind!=="structure"&&!r.recursive_equations){const p=parts(r.declaration);C("literal_full_header_"+r.qualified,p.header===r.header);C("literal_full_body_"+r.qualified,p.body===r.body);C("ordered_arguments_"+r.qualified,JSON.stringify(p.args)===JSON.stringify(r.args));}
 else if(r.recursive_equations)C("literal_recursive_equations_"+r.qualified,ex(s,"def",r.name)===r.recursive_equations);
}
for(const key of ["raw","family","actual","public","imported","full"]){
 const a=input.audits[key],list=key==="public"?input.api.public:key==="imported"?input.api.imported:key==="full"?[...input.api.public,...input.api.imported]:input.api.public.filter(r=>r.component===key);
 C("audit_identity_"+key,JSON.stringify(H.ident(a))===JSON.stringify(input.api.audit_identities[key]));
 const names=[...a.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);C("audit_order_"+key,JSON.stringify(names)===JSON.stringify(list.map(r=>r.qualified)));
 const examples=[...a.matchAll(/^example\b[\s\S]*?(?=^#print axioms|$(?![\s\S]))/gm)].map(m=>m[0].trim());
 C("audit_complete_count_"+key,examples.length===list.length);
 C("audit_argument_count_"+key,list.reduce((n,r)=>n+r.args.length,0)===input.api.counts[key].arguments);
 examples.forEach((e,i)=>{const r=list[i];if(!r)return;const p=parts(e.replace(/^example/,"theorem AUDIT_"+i));C("audit_binders_"+key+"_"+r.qualified,compact(p.binders)===compact(r.binders));
 const call=r.qualified+(r.args.length?" "+r.args.join(" "):"");
 if(r.kind==="theorem"){C("audit_full_type_"+key+"_"+r.qualified,compact(p.type)===compact(r.type));C("audit_full_application_"+key+"_"+r.qualified,compact(p.body)===compact("by exact "+call));}
 else {const expected=call+(r.type==="Prop"?" ↔":" =")+"("+r.body+")";C("audit_full_body_"+key+"_"+r.qualified,compact(p.type)===compact(expected));C("audit_definition_proof_"+key+"_"+r.qualified,compact(p.body)===compact("by "+(r.audit_proof||(r.type==="Prop"?"exact Iff.rfl":"rfl"))));}
 });
}
for(const n of ["length_formula","reflected_position"])C("literal_private_reuse_"+n,ex(input.sources.family,"theorem",n)===ex(input.owners["31f3f4b91913c418546718b3cc079cd57c8e05a0"],"theorem",n));
C("raw_foundation_only",JSON.stringify(input.sources.raw.split("\n").filter(s=>s.startsWith("import ")))===JSON.stringify(["import P196.Foundation"]));
C("actual_same_clock_kept",input.sources.actual.includes("Canonical (orbit 196 (tau - 2)) f N")&&input.sources.actual.includes("Canonical (orbit 196 (tau - 1)) e M")&&input.sources.actual.includes("(age : 2 ≤ tau)"));
C("actual_maps_derived_twice",(input.sources.actual.match(/have (firstMap|secondMap) := canonical_step_digits/g)||[]).length===2);
C("actual_no_replacement_predecessor",!/(canonical_exists|choose|Classical\.choose)/.test(input.sources.actual));
C("necessity_has_no_public_reset_premise",input.api.public.every(r=>!(/start0|start1|trueZeros|zero4|zero8|nine14/.test(r.binders))));
C("complete_two_map_predicate",input.api.public.find(r=>r.name==="CompleteTwoIncoming").body.includes("CompleteIncoming k M x ∧ Admissible N z ∧ nextWidth z N = M ∧"));
C("fixed_same_mask_equivalence",input.api.public.find(r=>r.name==="complete_second_incoming_iff").type.includes("∀ i, i < L k → z i = secondBlockParent choice i"));
C("last_block_uses_actual_reflected_head",input.sources.family.includes("show L k - 1 - (24 * t + 20) = 0 by omega"));
C("gap_reset_uses_two_physical_zero_cells",input.sources.family.includes("have gate21 := cell21.2.2.2.1 zero21")&&input.sources.family.includes("have gate22 := cell22.2.2.2.1 zero22"));
C("all_target_modes_inspected",input.sources.raw.includes("have grow : carry z M = 1")&&input.sources.raw.includes("next_column_overflow_interior z M 2"));
for(const op of input.inverse.operations){C("creation_forward_"+op.path,op.before===""&&H.ident(op.after).git_blob===op.after_identity.git_blob);C("creation_inverse_"+op.path,op.after.replace(op.after,op.before)==="");}
const first={false:[5,9,0,1,0,5,9,14,0,12,18,12,0,14,9,5,0,1,0,9,5,0,0,0],true:[5,9,0,1,0,5,14,13,10,12,8,12,10,13,14,5,0,1,0,9,5,0,0,0]};
const second={false:[2,9,10,0,0,2,14,16,9,15,18,15,9,16,14,2,0,0,10,9,2,0,0,0],true:[2,9,10,0,0,2,17,6,5,6,4,6,5,6,17,2,0,0,10,9,2,0,0,0]};
const carryProfile={false:[0,0,0,1,0,0,0,1,1,1,1,1,1,1,1,1,0,0,0,1,1,0,0,0,0],true:[0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0]};
for(const b of ["false","true"]){const q=second[b],c=[0];for(let i=0;i<24;i++)c.push(Math.floor((q[i]+c[i])/10));C("symbolic_period_carries_"+b,JSON.stringify(c)===JSON.stringify(carryProfile[b]));C("symbolic_period_cycle_"+b,c[24]===0&&c[21]===0);C("symbolic_profile_center_"+b,q[10]%2===0);C("symbolic_profile_symmetry_"+b,q.slice(0,21).every((v,i)=>v===q[20-i]));C("symbolic_profile_bounds_"+b,q.every(v=>0<=v&&v<=18)&&q[0]>0);
 const out=q.map((v,i)=>(v+c[i])%10);for(let r=0;r<24;r++){const reflected=r<21?out[20-r]:0;C("symbolic_profile_map_"+b+"_"+r,out[r]+reflected===first[b][r]);const reset=r===1||r===19?1:0;C("symbolic_inverse_balance_"+b+"_"+r,first[b][r]+10*(c[r+1]+(c[r+1]+reset)%2)===2*q[r]+c[r]+(c[r]+first[b][r])%2);}
}
let configurations=0;for(const b of [false,true])for(const a of [0,1])for(const c of [0,1])for(const d of [0,1])for(const e of [0,1]){const ys=first[String(b)],tr=[0,0],rs=r=>r===1?a:r===6?c:r===14?d:r===19?e:0;for(let r=0;r<23;r++)tr[r+2]=(tr[r]+ys[r]+rs(r+1))%2;const premises=(!b||(c===0&&d===0))&&tr[4]<=tr[5]&&(b||tr[8]<=tr[9])&&(d!==1||tr[14]===tr[15]);C("symbolic_mask_necessity_"+b+a+c+d+e,!premises||(a===1&&c===0&&d===0));if(a===1&&c===0&&d===0)C("symbolic_endpoint_trace_"+b+e,tr[20]===e&&tr[21]===0&&tr[22]===(1+e)%2&&tr[23]===0);configurations++;}
return {schema:"p196-second-incoming-executed-source-period-checks-v1",status:checks.every(x=>x.pass)?"ALL_EXECUTED_TEXT_AND_SYMBOLIC_PERIOD_CHECKS_PASS":"CHECKS_FAILED",passed:checks.filter(x=>x.pass).length,total:checks.length,failures:checks.filter(x=>!x.pass),checks,local_bit_configurations:configurations,scope:"Finite checks verify symbolic residue/bit lemmas only; no value of the family parameter k is instantiated, and no word search, parser, compiler or native gate is run.",native_runs:0,host_calls:0,provider_proofs:0,ref_mutations:0};