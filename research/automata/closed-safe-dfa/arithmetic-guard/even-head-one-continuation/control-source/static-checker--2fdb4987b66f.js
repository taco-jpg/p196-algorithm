function checkEvenHeadOneRepair(b,H){
 const checks=[];const c=(label,ok,detail)=>checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});
 const old=b.old,current=b.current,s0=b.old_source,s1=b.new_source;
 c("old source full identity",H.equal(H.textPin(s0),old.subject.source));
 c("new source full identity",H.equal(H.textPin(s1),current.subject.source));
 c("fresh source identity",old.subject.source.git_blob!==current.subject.source.git_blob);
 c("whole inverse endpoints",b.inverse.before_source===s0&&b.inverse.after_source===s1);
 let f=s0;for(const [i,o]of b.inverse.operations.entries()){c("forward region "+i,f.slice(o.before_start_utf16,o.before_start_utf16+o.before.length)===o.before);f=f.slice(0,o.before_start_utf16)+o.after+f.slice(o.before_start_utf16+o.before.length);}c("whole forward exact",f===s1);
 let r=s1;for(const [i,o]of [...b.inverse.operations].reverse().entries()){c("reverse region "+i,r.slice(o.after_start_utf16,o.after_start_utf16+o.after.length)===o.after);r=r.slice(0,o.after_start_utf16)+o.before+r.slice(o.after_start_utf16+o.after.length);}c("whole reverse exact",r===s0);
 c("one measured change",b.inverse.operations.length===1&&s1===s0.replace("  omega\n\ntheorem zero_stock_fifth","  rw [Nat.mul_add, Nat.mul_one, Int.ofNat_add]\n  omega\n\ntheorem zero_stock_fifth"));
 c("imports exact",H.equal(s0.match(/^import .*$/gm),s1.match(/^import .*$/gm)));
 c("options exact",H.equal(s0.match(/^set_option .*$/gm),s1.match(/^set_option .*$/gm)));
 c("eighteen audit lines literal",H.equal(s0.match(/^#print axioms .*$/gm),s1.match(/^#print axioms .*$/gm))&&s1.match(/^#print axioms .*$/gm).length===18);
 c("no forbidden proof directives",!/\b(sorry|admit|native_decide|axiom)\b/.test(s1.replace(/^#print axioms .*$/gm,"")));
 c("driver identity unchanged",H.equal(H.textPin(b.driver),old.public_type_audit.source)&&H.equal(old.public_type_audit,current.public_type_audit));
 c("twenty-four full examples",b.driver.match(/^\s*example\b/gm).length===24);
 c("all 33 declarations retained",old.own_declarations.length===33&&current.own_declarations.length===33);
 for(let i=0;i<33;i++){const a=old.own_declarations[i],d=current.own_declarations[i];c("header "+a.full_name,a.header===d.header&&a.header_sha256===d.header_sha256);c("original location "+a.name,s0.slice(a.source_utf16_start,a.source_utf16_start+a.header.length)===a.header);c("current location "+d.name,s1.slice(d.source_utf16_start,d.source_utf16_start+d.header.length)===d.header);const e0=old.own_declarations[i+1]?.source_utf16_start??s0.length,e1=current.own_declarations[i+1]?.source_utf16_start??s1.length;if(a.name!=="signed_stock_update")c("unchanged complete region "+a.name,s0.slice(a.source_utf16_start,e0)===s1.slice(d.source_utf16_start,e1));}
 c("exact original rejection",b.receipt.status==="REJECTED"&&b.receipt.exit_code===1&&b.receipt.adoptable_object===false&&b.receipt.original_invocations===1);
 c("original source receipt identity",H.equal(b.receipt.source,old.subject.source));
 c("original consumed identity",H.equal(b.consumed.target.source,old.subject.source));
 c("qualified rejection retained",H.equal(b.qualified.original,b.receipt)&&b.qualified.status==="REJECTED"&&b.qualified.usable_fresh_object===false);
 c("measured one error",b.stdout.match(/: error:/g)?.length===1&&b.stdout.includes(":338:2: error: omega could not prove the goal:"));
 c("measured cast expressions",b.stdout.includes("a := Int.ofNat (2 * (k + 1))")&&b.stdout.includes("b := Int.ofNat (2 * k)"));
 c("stdout receipt identity",H.textPin(b.stdout).bytes===b.receipt.stdout.bytes&&H.textPin(b.stdout).sha256===b.receipt.stdout.sha256);
 const reports=[...b.stdout.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(m=>({name:m[1],axioms:m[2]?m[2].split(",").map(x=>x.trim()).filter(Boolean):[]}));
 c("eighteen original ordered labels",H.equal(reports.map(x=>x.name),old.ordered_audits));
 c("only failed signed theorem has sorryAx",reports.filter(x=>x.axioms.includes("sorryAx")).length===1&&reports.find(x=>x.axioms.includes("sorryAx")).name.endsWith(".signed_stock_update"));
 c("exact official cast lemma",b.sdk.declaration==="@[norm_cast] theorem ofNat_add (n m : Nat) : (↑(n + m) : Int) = n + m := rfl");
 c("effective inherited complete-header overlay",H.equal(current.direct_defining_contracts.contracts[12],b.overlay.correction.current_contract));
 const providers=new Map(b.cache.restored_rows.map(x=>[x.module,x]));for(const x of b.cache.verified_new_guard_objects)providers.set(x.module,{module:x.module,...x.fresh});
 const own=current.subject.module;
 for(const m of current.complete_source_closure.modules){c("whole source "+m.module,H.equal(H.textPin(m.source_text),m.source));if(m.module===own){c("own uncompiled closure",m.object===null&&m.source_text===s1&&m.current_acceptance===null);}else{const q=providers.get(m.module);c("actual exact object "+m.module,!!q&&H.equal(q.source,m.source)&&H.equal(q.object,m.object));const prev=old.complete_source_closure.modules.find(x=>x.module===m.module);c("external body literal "+m.module,!!prev&&prev.source_text===m.source_text);}}
 c("complete 32-module closure",current.complete_source_closure.modules.length===32);
 c("same import topology",H.equal(current.complete_source_closure.graph,old.complete_source_closure.graph));
 for(const [i,contract]of current.direct_defining_contracts.contracts.entries()){const mod=current.complete_source_closure.modules.find(x=>x.module===contract.module);c("contract provider "+i,!!mod&&H.equal(mod.source,contract.source));c("whole defining contract "+i,!!mod&&mod.source_text.includes(contract.whole_declared_region));if(i!==12)c("other contract literal "+i,H.equal(contract,old.direct_defining_contracts.contracts[i]));}
 c("no new execution",Object.values(current.evaluation).every(x=>x===0));
 return{schema:"P196_EVEN_HEAD_ONE_REPAIR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass).length,checks,execution:{lean:0,providers:0,drivers:0,original_endpoints:0}};
}
