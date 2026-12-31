function reviewLower8UnfoldRepair(D,R,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,x)=>s.split(x).length-1;
 const s=D.source.raw,o=D.baseline.raw,a=D.audit.raw,d=D.delta.obj,f=D.failure.obj,author=D.author.obj,g=d.groups[0];
 ck("Exact current source pin",same(H.fingerprint(s),d.current));
 ck("Exact actual failed source pin",same(H.fingerprint(o),d.baseline)&&same(D.baseline.pin,f.source));
 ck("Exactly one proof span",d.groups.length===1&&g.occurrences===1);
 ck("Unique original span",count(o,g.old_text)===1);
 ck("Unique current span",count(s,g.new_text)===1);
 ck("Whole forward reconstruction",o.replace(g.old_text,g.new_text)===s);
 ck("Whole inverse reconstruction",s.replace(g.new_text,g.old_text)===o);
 function blocks(raw){const ms=[...raw.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)];return ms.map((m,k)=>({name:m[1],text:raw.slice(m.index,ms[k+1]?.index??raw.length)}));}
 const oldDecls=blocks(o),newDecls=blocks(s);
 ck("All declaration names and ordering exact",same(oldDecls.map(x=>x.name),newDecls.map(x=>x.name)));
 const changed=oldDecls.filter((x,k)=>x.text!==newDecls[k].text).map(x=>x.name);
 ck("Only immediate_endpoint_closed declaration body changes",same(changed,["immediate_endpoint_closed"]));
 const od=oldDecls.find(x=>x.name==="immediate_endpoint_closed").text,nd=newDecls.find(x=>x.name==="immediate_endpoint_closed").text;
 const oh=od.slice(0,od.indexOf(g.old_text))+g.old_text.split(":=")[0],nh=nd.slice(0,nd.indexOf(g.new_text))+g.new_text.split(":=")[0];
 ck("Changed private complete quantified header exact",oh===nh&&oh.includes("∀ tag a b c e beta gamma : Fin 2"));
 ck("Every other complete declaration and header exact",oldDecls.every((x,k)=>x.name==="immediate_endpoint_closed"||x.text===newDecls[k].text));
 ck("ImmediateEndpointPattern complete definition unchanged",oldDecls.find(x=>x.name==="ImmediateEndpointPattern").text===newDecls.find(x=>x.name==="ImmediateEndpointPattern").text);
 ck("Exact unfolding then kernel decide",g.new_text==="        ((bb=9 ∨ bb=14) → cc=9) := by\n  unfold ImmediateEndpointPattern\n  decide");
 const publicNames=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 ck("Two public22 interfaces preserved",publicNames.length===2&&publicNames.every(n=>R.declaration(s,n).groups.length===22&&same(R.declaration(s,n).groups,R.declaration(o,n).groups)));
 ck("Both entire public proof bodies exact",publicNames.every(n=>R.declaration(s,n).body===R.declaration(o,n).body));
 ck("Complete153772-byte full literal unchanged",D.audit.pin.bytes===153772&&same(D.audit.pin,f.full_literal_audit)&&same(D.audit.pin,author.full_literal_audit));
 ck("Imports and options unchanged",same(s.split("\n").filter(x=>/^(import|set_option) /.test(x)),o.split("\n").filter(x=>/^(import|set_option) /.test(x))));
 const markers=s.split("\n").filter(x=>x.startsWith("#eval IO.println"));
 ck("All five fixed markers unchanged",markers.length===5&&same(markers,o.split("\n").filter(x=>x.startsWith("#eval IO.println"))));
 ck("All five marker records present in complete actual log",markers.every(x=>D.log.raw.includes(JSON.parse(x.slice("#eval IO.println ".length)))));
 ck("Source ordered queries unchanged",same(s.split("\n").filter(x=>/^#(check|print axioms) /.test(x)),o.split("\n").filter(x=>/^#(check|print axioms) /.test(x))));
 ck("Four source and four complete audit query outputs",s.split("\n").filter(x=>/^#(check|print axioms) /.test(x)).length===4&&a.split("\n").filter(x=>/^#(check|print axioms) /.test(x)).length===4);
 const logPin={bytes:f.compiler_log.bytes,sha256:f.compiler_log.sha256,git_blob_sha1:f.compiler_log.git_blob_sha1,mode:f.compiler_log.mode};
 ck("Whole original compiler log matches failure and author",same(D.log.pin,logPin)&&author.actual_failure.compiler_log.git_blob_sha1===D.log.pin.git_blob_sha1);
 const errors=[...D.log.raw.matchAll(/\.lean:\d+:\d+: error:/g)].map(x=>x[0]);
 ck("Sole measured error is796:38 Decidable synthesis",same(errors,[".lean:796:38: error:"])&&D.log.raw.includes("Decidable")&&D.log.raw.includes("ImmediateEndpointPattern base q bb"));
 ck("Original failure remains zero-admission and consumed",f.status==="FAILED_SOURCE_COMPILE_ZERO_ADMISSION"&&f.claim_permanently_consumed===true&&author.old_source_claim_spent===true);
 ck("No proof holes/custom axioms/native_decide introduced",!/\b(sorry|admit|native_decide)\b|^\s*axiom\b/m.test(s));
 return{schema:"P196_CAP950_LOWER8_REPAIR02_FOCUSED_SOURCE_COMPARISONS_V1",count:checks.length,checks,failed:checks.filter(x=>!x.pass),all_declarations:oldDecls.length,unchanged_other_bodies:oldDecls.length-1,current_only:true,finite_128_cells_rerun:0,historical_suites_rerun:0,native:0,provider:0,refs:0};
}

