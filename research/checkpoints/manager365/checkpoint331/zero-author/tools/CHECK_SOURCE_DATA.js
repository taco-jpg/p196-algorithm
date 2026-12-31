"use strict";
return function check(input){
 const H=Function(input.hash.body)(),S=Function(input.scanner.body)(),P=Function(input.auditParser.body)();
 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b),JSON.stringify(a)===JSON.stringify(b)?undefined:{actual:a,expected:b});
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const norm=s=>P.mask(clean(s)).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const strip=s=>{s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}};
 for(const[k,v]of Object.entries(input))eq("identity:"+k,H.ident(v.body),v.identity);
 const src=input.source.body,ds=S.scan(src),own=ds.filter(d=>!d.private),parent=S.scan(input.parentSource.body);
 const pub=P.blocks(input.public.body),full=P.blocks(input.full.body),old=P.blocks(input.parentFull.body);
 const api=JSON.parse(input.api.body),inv=JSON.parse(input.inverse.body),supply=JSON.parse(input.supply.body);
 const stat=a=>({queries:a.length,arguments:a.reduce((s,x)=>s+x.args.length,0),full_body_assertions:a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length});
 eq("public-counts",stat(pub),{queries:5,arguments:68,full_body_assertions:3});
 eq("parent-counts",stat(old),{queries:308,arguments:2570,full_body_assertions:171});
 eq("full-counts",stat(full),{queries:313,arguments:2638,full_body_assertions:174});
 eq("source-declarations",ds.length,10);eq("source-private",ds.filter(x=>x.private).length,5);
 eq("full-unique-queries",new Set(full.map(x=>x.query)).size,313);
 eq("api-counts-public",api.counts.public,stat(pub));eq("api-counts-parent",api.counts.inherited,stat(old));eq("api-counts-full",api.counts.full,stat(full));
 eq("sole-import",[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenNineDepartureExit"]);
 add("options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 for(const token of ["sorry","admit","axiom","unsafe","native_decide","by_contra","Nat.find","decide","interval_cases","fin_cases"]){add("no-"+token,!new RegExp("\\b"+token.replace(".","\\.")+"\\b").test(P.mask(src)));}
 for(let i=0;i<old.length;i++){eq("inherited-query:"+i,full[i].query,old[i].query);eq("inherited-whole-assertion:"+i,full[i].block,old[i].block);eq("inherited-arguments:"+i,full[i].args,old[i].args);}
 for(let i=0;i<own.length;i++){
  const d=own[i],a=pub[i],x=api.public[i],q=d.qualified;
  eq("public-query:"+q,a.query,q);eq("public-binders:"+q,a.binders,d.binders);eq("public-args:"+q,a.args,d.args);
  const wanted=d.kind==="def"?q+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")":clean(d.type);
  eq("public-full-type:"+q,norm(a.type),norm(wanted));
  eq("public-full-proof:"+q,norm(a.proof),norm(d.kind==="def"?"exact Iff.rfl":"exact "+q+" "+d.args.join(" ")));
  add("public-namespace:"+q,a.opens.includes(d.namespace));
  eq("appended-query:"+q,full[old.length+i].query,q);eq("appended-whole-assertion:"+q,full[old.length+i].block,a.block);
  add("appended-namespace:"+q,full[old.length+i].opens.includes(d.namespace));
  eq("api-name:"+q,x.name,q);eq("api-kind:"+q,x.kind,d.kind);eq("api-header:"+q,x.header,d.header);eq("api-binders:"+q,x.binders,d.binders);
  eq("api-args:"+q,x.args,d.args);eq("api-arity:"+q,x.arity,d.arity);eq("api-type:"+q,x.type,clean(d.type));
  eq("api-body:"+q,x.body,d.kind==="def"?clean(d.body):null);eq("api-declaration:"+q,x.source_declaration,clean(d.declaration));
 }
 eq("all-header-count",api.all_source_declarations.length,10);
 for(const d of ds){const x=api.all_source_declarations.find(x=>x.name===d.name);eq("all-header:"+d.name,x.header,d.header);eq("all-args:"+d.name,x.args,d.args);eq("all-type:"+d.name,x.type,clean(d.type));eq("all-definition:"+d.name,x.definition_body,d.kind==="def"?clean(d.body):null);}
 for(const n of ["Cell","actual_ng_cell"]){const d=ds.find(x=>x.name===n),p=parent.find(x=>x.name===n),copy=api.copied_private_declarations.find(x=>x.name===n);eq("literal-parent-private:"+n,clean(d.declaration),clean(p.declaration));eq("api-private:"+n,copy.declaration,clean(d.declaration));eq("inverse-private:"+n,inv.copied_private_declarations.find(x=>x.name===n),copy);}
 eq("used-contract-count",api.used_imported_contracts.length,25);
 for(const c of api.used_imported_contracts){const b=old.find(x=>x.query===c.query);add("used-present:"+c.query,!!b);if(!b)continue;eq("used-whole:"+c.query,c.full_assertion,b.block);eq("used-binders:"+c.query,c.binders,b.binders);eq("used-args:"+c.query,c.args,b.args);eq("used-type:"+c.query,c.type,b.type);eq("used-proof:"+c.query,c.proof,b.proof);}
 const owners={entry:"EightEntrySystem",carry_data:"EightSeventeenCarryData",older:"EightSeventeenOlderData",uniform:"TenPhaseWalk"};
 for(const[k,name]of Object.entries(owners)){eq("source-owner:"+k,api.actual_source_owners[k],input[k].identity);add("source-owner-definition:"+k,S.scan(input[k].body).some(d=>d.name===name));}
 eq("foundation-owner",api.actual_source_owners.foundation,input.foundation.identity);
 for(const[n,p]of [["ten_phase_with_nine_zero_gate","ten_phase_to_existing_exit_with_nine"],["seventeen_fifteen_nine_zero_gate","seventeen_fifteen_nine_departure"]]){
  const d=ds.find(x=>x.name===n),oldD=parent.find(x=>x.name===p),at=P.top(d.type,"∧");
  eq("literal-parent-binders:"+n,d.binders,oldD.binders);eq("literal-parent-args:"+n,d.args,oldD.args);
  add("whole-parent-conjunction:"+n,at>=0);eq("whole-parent-first:"+n,norm(strip(d.type.slice(0,at))),norm(strip(oldD.type)));
  eq("parent-once:"+n,(P.mask(d.body).match(new RegExp("\\b"+p+"\\b","g"))||[]).length,1);
  const j=api.parent_joins.find(x=>x.name===n);eq("join-parent-type:"+n,j.parent_result,oldD.type);eq("join-result:"+n,j.result,d.type);
 }
 const gate=ds.find(d=>d.name==="refine_supplied_nine_zero_gate").body;
 const at=(a,b)=>gate.indexOf(a)>=0&&gate.indexOf(b)>gate.indexOf(a);
 add("same-old-restriction",gate.includes("old count positive bounded walk nine"));
 add("same-exit-before-room",at("have exactExit : j = s + 1","have nextRoom : s + 1 < W"));
 add("room-before-uv",at("have nextRoom : s + 1 < W","nine_uv_zero_ports W u v q s"));
 add("same-full-departure",gate.includes("have departedAt : NineDepartureExitData W P q h p g s := departed"));
 add("same-next-q-zero",gate.includes("have qZero : q (s + 1) = 0 := departedAt.2.1"));
 add("same-previous-q8",gate.includes("have previousEight : q (s - 1) = 8 := departedAt.1.1"));
 add("same-last-walk",gate.includes("walk (count - 1) (by omega)"));
 add("state-index",gate.includes("i + 2 * (count - 1) = s - 2"));
 add("middle-index",gate.includes("i + 2 * (count - 1) + 1 = s - 1"));
 add("same-middle-kept",gate.includes("have keptMiddle := middle"));
 add("same-ordinary-inlets",gate.includes("rw [adjacent] at ul vl alternatives"));
 add("phase-zero-not-new",gate.includes("have phaseZero : m = 0 ∧ n = 0"));
 add("same-phase-rewrite",gate.includes("rw [m0, n0] at state keptMiddle"));
 add("no-replacement-choice",!/Classical\.choose|canonical_exists|previous_columns|Nat\.find/.test(P.mask(gate)));
 const physical=ds.find(d=>d.name==="nine_uv_zero_ports").body;
 eq("one-zero-lemma-two-uses",(P.mask(physical).match(/\bzero_output_reflected_zero\b/g)||[]).length,2);
 add("v-current-map",physical.includes("rw [vq s (by omega), vl, nine] at vc"));
 add("v-next-map",physical.includes("rw [vq (s + 1) room, zero, vInner0] at vcNext"));
 add("u-current-map",physical.includes("rw [uv s (by omega), ul, v4] at uc"));
 add("u-next-map",physical.includes("rw [uv (s + 1) room, vNext0, uInner0] at ucNext"));
 add("v-parity-before-next",physical.indexOf("have vInner0")<physical.indexOf("have vcNext"));
 add("u-parity-before-next",physical.indexOf("have uInner0")<physical.indexOf("have ucNext"));
 add("zero-lemma-complete-cell",ds.find(d=>d.name==="zero_output_reflected_zero").binders.includes("cell : Cell x 0 l 0 lo bi"));
 const data=ds.find(d=>d.name==="NineZeroCarryGateData").body;
 const ports=[
 "NineDepartureExitData W P q h p g s",
 "TenCarryPhaseAt W P q h p g u v (s - 2) 0 0",
 "TenPhaseMiddleAt W P q h p g u v (s - 1) 0 0",
 "carry u s = 0 ∧ carry v s = 1","u s = 2 ∧ v s = 4",
 "carry u (W - s) = 0 ∧ carry v (W - s) = 0",
 "carry u (s + 1) = 0 ∧ carry v (s + 1) = 0",
 "carry u (W - (s + 1)) = 0 ∧ carry v (W - (s + 1)) = 0",
 "u (s + 1) = 0 ∧ v (s + 1) = 0",
 "carry u (s + 2) = 0 ∧ carry v (s + 2) = 0",
 "carry u (W - (s + 2)) = 0 ∧ carry v (W - (s + 2)) = 0"
 ];ports.forEach((x,i)=>add("complete-port:"+i,norm(data).includes(norm(x))));
 add("no-new-q-inner-cut",!data.includes("carry q (W - (s + 2))"));
 const endpoint=ds.find(d=>d.name==="seventeen_fifteen_nine_zero_gate").body;
 add("actual-same-system",endpoint.includes("have system := old.1.1.1"));
 add("actual-same-system-order",endpoint.includes("⟨_large, _width, _ctx, _aa, _ar, au, av, _endA, _endR, endU, endV,\n      _mapA, _mapR, mapU, mapV, _ports⟩"));
 add("actual-room-from-center",endpoint.includes("have center := supplied.1.1"));
 add("actual-same-restriction",endpoint.includes("au av endU endV mapU mapV room supplied.2"));
 const watched=new Set(["L","W","P","J","q","h","p","g","u","v","s","i","j","m","n","k","count"]);
 for(const d of own.filter(x=>x.kind==="def")){
  const bound=new Set(d.args);for(const m of d.body.matchAll(/[∀∃]\s+([^,]+),/g))for(const x of m[1].match(/[A-Za-z_]\w*/g)||[])bound.add(x);
  const missing=[...new Set(d.body.match(/[A-Za-z_]\w*/g)||[])].filter(x=>watched.has(x)&&!bound.has(x));eq("bound-identifiers:"+d.name,missing,[]);
 }
 const regenerated=Function(input.generator.body)()(src,input.parentFull.body,input.scanner.body,input.auditParser.body);
 eq("public-regenerated",regenerated.public,input.public.body);eq("full-regenerated",regenerated.full,input.full.body);
 eq("source-inverse-before",inv.source.before,null);eq("source-inverse-added",inv.source.added_bytes,src);
 eq("public-inverse-before",inv.public_audit.before,null);eq("public-inverse-added",inv.public_audit.added_bytes,input.public.body);
 let f=input.parentFull.body;const ops=inv.full_audit.operations.slice().sort((a,b)=>b.offset-a.offset);
 for(const o of ops){eq("forward-span:"+o.offset,f.slice(o.offset,o.offset+o.old.length),o.old);f=f.slice(0,o.offset)+o.new+f.slice(o.offset+o.old.length);}
 eq("full-forward",f,input.full.body);let r=f;
 for(const o of ops.slice().reverse()){eq("reverse-span:"+o.offset,r.slice(o.offset,o.offset+o.new.length),o.new);r=r.slice(0,o.offset)+o.old+r.slice(o.offset+o.new.length);}
 eq("full-reverse",r,input.parentFull.body);
 eq("unchanged-parent",inv.unchanged_parent_source,input.parentSource.identity);
 add("carry-owner",!/\bFoldedDecimal\.carry\b/.test(P.mask(input.full.body)));
 add("raw-no-return-input",!/\b(FirstGReturn|PostReturn)\b/.test(ds.find(d=>d.name==="seventeen_fifteen_nine_zero_gate").binders));
 add("supply-no-new-caller",supply.no_added_inputs===true&&supply.no_new_witness===true&&supply.no_new_actual_wrapper===true&&supply.no_finite_k_bound===true);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196.q9-zero-gate.checks.v1",status:failed.length?"AUTHOR_CHECKS_REQUIRE_REVIEW":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},counts:{public:stat(pub),full:stat(full)},checks,execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};