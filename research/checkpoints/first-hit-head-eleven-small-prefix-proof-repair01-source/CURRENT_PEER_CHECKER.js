function focusedHeadElevenRepair(data,H){
 const checks=[];function ck(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Object.assign(Error(id),{retained_checks:checks});}
 for(const [key,pin]of Object.entries(data.expected))ck("whole-input:"+key,H.fingerprint(data[key]).git_blob_sha1===pin,pin);
 const d=JSON.parse(data.delta),prior=JSON.parse(data.original_peer);
 for(const [field,key]of [["failed_source","original"],["repaired_source","current"],["unchanged_full_audit","audit"]])ck("delta-binding:"+field,d[field].git_blob_sha1===data.expected[key],d[field]);
 ck("complete-log-binding",d.failed_native.complete_log===data.expected.failure_log,d.failed_native);
 ck("prior89-retained",prior.source.git_blob_sha1===data.expected.original&&prior.full_literal_audit.git_blob_sha1===data.expected.audit&&prior.current_comparisons===89&&prior.mathematical_assessments===15,"No prior suite rerun.");
 ck("three-spans",d.changes.length===3,d.changes.length);
 let forward=data.original;for(let i=0;i<3;i++){let c=d.changes[i];ck("unique-forward:"+i,forward.split(c.before).length===2,c.before);forward=forward.replace(c.before,c.after);}
 ck("whole-forward",forward===data.current,H.fingerprint(forward));
 let inverse=data.current;for(let i=2;i>=0;i--){let c=d.changes[i];ck("unique-inverse:"+i,inverse.split(c.after).length===2,c.after);inverse=inverse.replace(c.after,c.before);}
 ck("whole-inverse",inverse===data.original,H.fingerprint(inverse));
 function decls(raw){const ms=[...raw.matchAll(/^(private )?(theorem|def) ([A-Za-z_][A-Za-z0-9_]*)/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??raw.length;const q=raw.slice(m.index,end).search(/^#check /m);if(q>=0)end=m.index+q;const whole=raw.slice(m.index,end).trimEnd(),sep=whole.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],header:whole.slice(0,sep).trimEnd(),body:whole.slice(sep+2).trim(),whole,line:raw.slice(0,m.index).split("\n").length};});}
 function arity(d){let s=d.header.slice(d.header.indexOf(d.name)+d.name.length).trimStart(),n=0;while(s.startsWith("(")){let dep=1,i=1;for(;i<s.length&&dep;i++){if(s[i]==="(")dep++;if(s[i]===")")dep--;}const g=s.slice(1,i-1);n+=g.slice(0,g.indexOf(":")).trim().split(/\s+/).length;s=s.slice(i).trimStart();}return n;}
 const old=decls(data.original),now=decls(data.current),changed=[];
 ck("declaration-inventory",JSON.stringify(old.map(x=>[x.name,x.kind,x.private]))===JSON.stringify(now.map(x=>[x.name,x.kind,x.private])),now.length);
 for(let i=0;i<old.length;i++){ck("header:"+old[i].name,old[i].header===now[i].header,H.fingerprint(now[i].header));if(old[i].body!==now[i].body)changed.push(now[i].name);else ck("unchanged-whole:"+old[i].name,old[i].whole===now[i].whole,H.fingerprint(now[i].whole));}
 const wanted=["growing_five_ten_zero","physical_head_eleven_small_boundary","same_profiled_head_eleven_small_prefix"];
 ck("only-three-proof-bodies",JSON.stringify(changed)===JSON.stringify(wanted),changed);
 const defs=now.filter(x=>x.kind==="def");
 ck("all-definitions",defs.every(x=>old.find(y=>y.name===x.name).whole===x.whole),defs.map(x=>x.name));
 const publics=now.filter(x=>x.kind==="theorem"&&!x.private);
 ck("complete-public-arities",JSON.stringify(publics.map(arity))===JSON.stringify([8,8,9,7,0]),publics.map(x=>({name:x.name,arity:arity(x)})));
 ck("prior-public-inventory",JSON.stringify(publics.map(x=>x.name))===JSON.stringify(prior.interfaces.map(x=>x.name)),prior.interfaces);
 const lines=(s,re)=>s.split("\n").filter(l=>re.test(l));
 ck("source10-queries",JSON.stringify(lines(data.current,/^#(?:check|print axioms) /))===JSON.stringify(lines(data.original,/^#(?:check|print axioms) /))&&lines(data.current,/^#(?:check|print axioms) /).length===10,"Exact ordered source outputs.");
 ck("audit10-queries",lines(data.audit,/^#(?:check|print axioms) /).length===10&&prior.queries.audit===10,"Whole full audit unchanged.");
 ck("imports",JSON.stringify(lines(data.current,/^import /))===JSON.stringify(lines(data.original,/^import /)),"Exact imports.");
 ck("options",JSON.stringify(lines(data.current,/^set_option /))===JSON.stringify(lines(data.original,/^set_option /)),"No resource or diagnostic change.");
 const scalar=now.find(x=>x.name===wanted[0]).body;
 ck("multiple-identity",scalar.includes("have division := Nat.mod_add_div (x+a) 10")&&scalar.includes("have multiple : x+a=10*((x+a)/10)"),"Zero remainder gives exact multiple10.");
 ck("quotient-exhaustive",scalar.includes("have choices : (x+a)/10=0 ∨ (x+a)/10=1"),"Original bounds imply quotient0/1.");
 ck("zero-closed-row",scalar.includes("have xzero : x=0 := by omega")&&scalar.includes("rw [zero,xzero] at row"),"Row5=10 contradiction.");
 ck("one-closed-rows",scalar.includes("have xcases : x=9 ∨ x=10 := by omega")&&scalar.includes("rw [one,nine] at row")&&scalar.includes("rw [one,ten] at row"),"Rows5=10 and6=10 contradictions.");
 const physical=now.find(x=>x.name===wanted[1]).body,selected=now.find(x=>x.name===wanted[2]).body;
 ck("existing-nextColumns-alias",physical.includes("let B := nextColumns Q W")&&data.growing_parent.includes("let B := nextColumns Q W"),"Same B.");
 ck("existing-head-equation",physical.includes("change Q 0=B 0+9 at headEquation\n    rw [head] at headEquation")&&data.growing_parent.includes("carry Q 1=1 ∧ Q 0=B 0+9"),"Definitionally expose the original equation; head11 gives B0=2.");
 ck("existing-selected-column-alias",selected.includes("let B := columnSum e L")&&selected.includes("change columnSum e L (b-1)≤1"),"Definitionally identical goal.");
 ck("existing-last-low-disjunction",selected.includes("(inlet.1.2 before bCases).2.2.2.1")&&data.lowhigh.includes("(B (b-1)=0 ∨ B (b-1)=1)"),"Same selected parent supplies0/1.");
 const errors=[...data.failure_log.matchAll(/^OneEightLow111FirstHitHeadElevenSmallPrefixCore\.lean:(\d+):(\d+): error:/gm)].map(m=>({line:Number(m[1]),column:Number(m[2])}));
 ck("four-actual-diagnostics",errors.length===4,errors);
 const mapped=errors.map(e=>old.filter(x=>x.line<=e.line).at(-1).name);
 ck("three-measured-locations-covered",JSON.stringify([...new Set(mapped)])===JSON.stringify(wanted),mapped);
 ck("new-source-native-pending",d.status==="SOURCE_ONLY_UNCOMPILED"&&d.claimed_native_success===false,d.status);
 ck("no-new-proof-bypass",!d.changes.some(x=>/native_decide|\bsorry\b|\badmit\b|\baxiom\b|set_option/.test(x.after)),"Ordinary proof and definitional exposure only.");
 return{schema:"p196-genuine-head-eleven-repair-current-comparisons-v1",status:"PASS_GENUINE_FOCUSED_SOURCE_REPAIR_NATIVE_PENDING",comparison_count:checks.length,checks,changed_declarations:changed,unchanged_declarations:now.length-changed.length,headers:now.length,definitions:defs.length,public_arities:publics.map(arity),old89_reexecuted:false,old_scalar_suites_reexecuted:false,native_execution:0,provider_execution:0};
}
