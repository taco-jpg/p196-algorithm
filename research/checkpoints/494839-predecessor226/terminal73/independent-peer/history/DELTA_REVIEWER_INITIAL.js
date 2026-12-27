function checkTerminal73AggregateDelta(ctx,H){
 const out=[],add=(id,pass)=>out.push({id,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const v=ctx.inverse.value,old=ctx.old.text,cur=ctx.current.text;
 add("whole_before_exact",old===v.whole_before);add("whole_after_exact",cur===v.whole_after);
 add("before_identity",eq(H.pin(old),v.original));add("after_identity",eq(H.pin(cur),v.current));add("four_regions",v.regions.length===4);
 let f=old;for(const r of [...v.regions].reverse()){add("before_region:"+r.start,f.slice(r.start,r.start+r.before.length)===r.before);f=f.slice(0,r.start)+r.after+f.slice(r.start+r.before.length);}add("whole_forward",f===cur);
 const mapped=[];let delta=0;for(const r of v.regions){mapped.push({...r,currentStart:r.start+delta});delta+=r.after.length-r.before.length;}let back=cur;for(const r of mapped.reverse()){add("after_region:"+r.currentStart,back.slice(r.currentStart,r.currentStart+r.after.length)===r.after);back=back.slice(0,r.currentStart)+r.before+back.slice(r.currentStart+r.after.length);}add("whole_reverse",back===old);
 const names=[...old.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);add("37_finite_declarations",names.length===37);
 const changed=new Set([73,74,75,76].map(p=>"deadStep"+p));
 for(const n of names){const x=ctx.extract(ctx.old,"P196.W20ScalarT240.Terminal73ThreeCellFinite",n,H),y=ctx.extract(ctx.current,"P196.W20ScalarT240.Terminal73ThreeCellFinite",n,H);add(n+":type_exact",x.type===y.type);if(changed.has(n)){const p=n.slice(-2);add(n+":new_conjunction_first",y.body.startsWith(" by\n  intro c\n  simp only [dead"+p+", List.all_append, Bool.and_eq_true, and_assoc]\n  exact "));add(n+":same_tuple",x.body.split(" using\n    ")[1]===y.body.split("\n  exact ")[1]);}else add(n+":whole_exact",x.full===y.full);}
 add("imports_exact",eq(old.match(/^import .+$/gm),cur.match(/^import .+$/gm)));add("options_exact",eq(old.match(/^set_option .+$/gm),cur.match(/^set_option .+$/gm)));add("prints_exact",eq(old.match(/^#print axioms .+$/gm),cur.match(/^#print axioms .+$/gm)));
 add("actual_byte_exact",ctx.actual.pin.git_blob==="792bd392a135c979212bfd5581c689fae54965fa"&&eq(H.pin(ctx.actual.text),ctx.actual.pin));
 add("preventive_not_observed",v.status==="SOURCE_INFERRED_PREVENTIVE_NO_NATIVE_DIAGNOSTIC"&&v.native_invocations===0&&v.emitter_reinvocations===0);
 add("emitter_before_identity",eq(H.pin(v.emitter.whole_before),v.emitter.before));add("emitter_after_identity",eq(H.pin(v.emitter.whole_after),v.emitter.after));
 const lineOld=v.emitter.whole_before.split("\n").find(x=>x.includes('text+="theorem deadStep"')),lineCur=v.emitter.whole_after.split("\n").find(x=>x.includes('text+="theorem deadStep"'));
 add("emitter_only_template_line",!!lineOld&&!!lineCur&&v.emitter.whole_before.replace(lineOld,lineCur)===v.emitter.whole_after);
 return {schema:"p196-terminal73-threecell-independent-aggregate-delta-v1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",original:ctx.old.pin,current:ctx.current.pin,actual:ctx.actual.pin,inverse:ctx.inverse.pin,checks:out,summary:{total:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length},inherited_saved_comparison:ctx.saved,physical_evaluations:0,emitter_calls:0,native_calls:0};
}
