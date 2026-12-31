function reviewLeastDepartureRepair(x,H){
 const fp=H.fingerprint,eq=(a,b)=>H.canon(a)===H.canon(b),checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},d=JSON.parse(x.delta),j=JSON.parse(x.join),oldPeer=JSON.parse(x.prior_peer),failure=JSON.parse(x.failure);
 C("Exact original failed source",fp(x.original).git_blob_sha1==="84c5cdaf47d69a3f558f7607e0290843a0644705");
 C("Exact repaired source",fp(x.current).git_blob_sha1==="4a81c43ceecd2cb041a861390579ad316483038f");
 C("Exact unchanged complete literal audit",fp(x.audit).git_blob_sha1==="0c4f06e452fdfce5437b2fedc5e586b01d2e0965");
 C("Exact actual rejected compiler log",fp(x.log).git_blob_sha1==="d9ff4b6e8c6c1eaf587b3d9e9dd46123289bc054");
 C("Exact prior independent source peer",fp(x.prior_peer).git_blob_sha1==="84e968840d47fe0760dd95d1fd148ffd306ad036");
 C("Exact already-published native failure",fp(x.failure).git_blob_sha1==="127e5dd7689dc826748c67b49a06d998ab97d19c");
 C("Exact retained complete type input",fp(x.types).git_blob_sha1==="5e0ce637b647e47a0643037c772c89c9a9be25d2");
 C("Exactly two old compiler errors",Array.from(x.log.matchAll(/^.*: error:/gm)).length===2&&x.log.includes(":150:6: error:")&&x.log.includes(":184:45: error:"));
 C("Old incomplete proof output retained as failure",x.log.includes("sorryAx")&&failure.schema==="p196-root-original-native-failure-v1");
 C("Prior250/18 review preserved rather than repeated",oldPeer.current_comparisons===250&&oldPeer.mathematical_assessments===18);
 C("Only two exact repair spans",d.changes.length===2&&eq(d.baseline,fp(x.original))&&eq(d.current,fp(x.current))&&eq(d.unchanged_full_literal_audit,fp(x.audit)));
 let f=x.original;
 for(const c of d.changes){C(c.name+" unique forward",f.split(c.before).length===2);f=f.replace(c.before,c.after);}
 C("Complete exact forward source equality",f===x.current);
 let b=x.current;for(const c of [...d.changes].reverse()){C(c.name+" unique inverse",b.split(c.after).length===2);b=b.replace(c.after,c.before);}
 C("Complete exact inverse source equality",b===x.original);
 const declarations=s=>{const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const text=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\n#check",m.index));return {name:m[1],text,header:text.slice(0,text.indexOf(":="))};});};
 const os=declarations(x.original),ns=declarations(x.current),changed=["zero_run_word_getD","terminal_scalar"];
 C("All19 declaration names and order unchanged",os.length===19&&eq(os.map(v=>v.name),ns.map(v=>v.name)));
 for(let i=0;i<os.length;i++){C(os[i].name+" complete unchanged header",os[i].header===ns[i].header);if(!changed.includes(os[i].name))C(os[i].name+" complete unchanged declaration",os[i].text===ns[i].text);}
 C("Only the specified two private proof bodies differ",eq(os.filter((v,i)=>v.text!==ns[i].text).map(v=>v.name),changed));
 const defs=ns.filter(v=>v.header.startsWith("def "));
 C("All four original mathematical definitions retained",defs.length===4&&eq(defs.map(v=>v.name),["ZeroDeparturePort","ZeroDepartureCore","HeadElevenZeroDepartureProfiled","FullHeadElevenZeroDepartureCases"]));
 C("Compact join binds exact current source and unchanged audit",eq(j.current_source,fp(x.current))&&eq(j.unchanged_full_literal_audit,fp(x.audit)));
 C("Compact join binds exact original complete type map",eq(j.complete_type_input,fp(x.types)));
 C("Compact join retains all three9/7/0 interfaces",eq(j.interfaces.map(v=>v.arity),[9,7,0])&&j.interfaces.every(v=>ns.find(n=>n.name===v.name)?.header===v.header));
 C("All four definition origin rebindings preserve original bytes",j.definition_origin_rebindings.length===4&&j.definition_origin_rebindings.every(v=>eq(v.old_source,fp(x.original))&&eq(v.current_source,fp(x.current))&&v.definition_bytes==="unchanged")&&eq(j.definition_origin_rebindings.map(v=>v.name),defs.map(v=>v.name)));
 const types=JSON.parse(x.types);
 C("Retained type reader exact",eq(j.retained_reader,fp(types.reader.text)));
 C("Retained type renderer exact",eq(j.retained_renderer,fp(types.renderer.text)));
 const queries=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 C("Six complete source queries unchanged",queries(x.current).length===6&&eq(queries(x.current),queries(x.original)));
 C("Six complete literal queries retained",queries(x.audit).length===6);
 C("Current exact direct parent import retained",eq(x.current.match(/^import .+$/gm),["import OneEightLow111FirstHitHeadElevenZeroRunLateCore"]));
 C("Strict source options unchanged",eq(x.current.match(/^set_option .+$/gm),x.original.match(/^set_option .+$/gm)));
 C("No current proof placeholder or trust bypass",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(x.current));
 const word=ns.find(v=>v.name==="zero_run_word_getD").text,scalar=ns.find(v=>v.name==="terminal_scalar").text;
 C("Replicate access carries explicit subtracted index bound",word.includes("have insideTail : i-3<m := by omega"));
 C("Replicate simplification selects only the justified some branch",word.includes("simp only [List.getElem?_replicate,if_pos insideTail,Option.getD_some]"));
 C("Scalar retains bounded remainder decomposition",scalar.includes("Nat.mod_add_div x 10")&&scalar.includes("Nat.mod_lt x (by decide : 0<10)"));
 C("Scalar obtains upper bound before selecting high alternative",scalar.indexOf("have vBound : v≤10")<scalar.indexOf("have vTen : v=10"));
 C("Scalar exposes same reflected carry and remainder",scalar.includes("have hOne : h=1 := by omega")&&scalar.includes("have remNine : x%10=9 := by omega"));
 C("Scalar obtains original x=9 from bound and decomposition",scalar.includes("have xNine : x=9 := by omega"));
 C("Scalar excludes zero incoming bit with exact below-ten division",scalar.includes("have below : x+a<10 := by omega")&&scalar.includes("have divided : (x+a)/10=0 := Nat.div_eq_of_lt below"));
 C("Scalar constructs all four original conclusions",scalar.includes("exact ⟨xNine,vTen,hOne,aOne⟩"));
 C("No additional assumptions introduced anywhere",ns.every((v,i)=>v.header===os[i].header));
 return {schema:"p196-root-focused-zero-departure-repair-checks-v1",status:"PASS_EXACT_PRIVATE_PROOF_REPAIR_NATIVE_PENDING",reviewer:"/root",current_comparisons:checks.length,checks,prior_source_suite_repeated:false,author_suite_repeated:false,native_execution:0,provider_execution:0};
}