function verifyOriginal18EarlierSeven(input){
 const U=Function(input.utility_factory)(), checks=[], ck=(name,ok)=>checks.push({name,passed:!!ok}),nodes=input.source_nodes;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rows=input.closure.rows,order=new Map(nodes.map((n,i)=>[n.module,i]));let edges=0;
 ck("seven complete sources",nodes.length===7&&rows.length===7);
 for(let i=0;i<nodes.length;i++){const n=nodes[i],id=U.rawIdentity(U.utf8Encode(n.body)),r=rows[i];ck("full identity "+n.module,id.computed_git_blob===n.git_blob&&id.computed_git_blob===r.computed_git_blob&&id.bytes===r.bytes&&id.sha256===r.sha256);const imports=n.body.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());ck("exact imports "+n.module,same(imports,n.imports));for(const d of imports){if(d==="Std")continue;edges++;ck("closed preceding dependency "+n.module+"<-"+d,order.has(d)&&order.get(d)<i);}}
 ck("seven internal edges",edges===7);
 for(let i=0;i<2;i++){const e=input.api.endpoints[i],s=nodes[5+i].body,a=input.audits[i],h=e.full_header;ck("exact complete source header "+i,s.includes(h+" := by"));ck("full imported example header "+i,a.includes(h.replace(new RegExp("^theorem "+e.name),"example")+" :="));ck("complete literal application "+i,a.replace(/\s+/g," ").includes(e.name+" "+e.arguments.join(" ")));ck("full arity "+i,e.arguments.length===(i?15:14));ck("source axiom command "+i,s.includes("#print axioms "+e.name));ck("audit axiom command "+i,a.includes("#print axioms "+e.module+"."+e.name));ck("no placeholder in source "+i,!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(s.replace(/\/\-[\s\S]*?\-\//g,"")));ck("literal audit contains no declaration doc token "+i,!a.includes("/--"));}
 const fn=Function(input.diagnostic_source+";return enumerateEarlierInputPrefix;")(),target=[10,4,7,4,9,18,9];
 ck("complete nongrowing diagnostic exact",same(fn(target,0),input.diagnostic.nongrowing));
 ck("complete growing diagnostic exact",same(fn(target,1),input.diagnostic.growing));
 ck("growing sixth layer empty",input.diagnostic.growing.layerCounts[5]===0);
 ck("three exact nongrowing profiles",input.diagnostic.nongrowing.traces.length===3&&same(input.diagnostic.nongrowing.traces,input.contract.nongrowing_profiles));
 let bound=true;for(let e=0;e<=1;e++)for(let z=0;z<=1;z++)for(let m=0;m<10;m++)if(m+(7+9*e+z)%10>17)bound=false;
 ck("all40 delayed-remainder scalar cases bound17",bound);
 ck("first theorem uses existing classifier",nodes[5].body.includes("ten_four_seven_earlier_incoming_profiles"));
 ck("second theorem retains complete first result",nodes[6].body.includes("refine ⟨hOld, ?_⟩")&&nodes[6].body.includes("sixth_eighteen_forces_nongrowing_predecessor"));
 ck("three explicit complete array profiles",input.api.definition.includes("[5, 2, 3, 12, 4, 9, 4]")&&input.api.definition.includes("[5, 2, 3, 12, 9, 8, 9]")&&input.api.definition.includes("[5, 2, 3, 12, 9, 8, 14]"));
 const failures=checks.filter(x=>!x.passed);return{schema:"p196-earlier-seven-author-checks-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY",count:checks.length,failed:failures.length,failures,checks,scope:{sources:2,endpoints:2,arguments:[14,15],closure_nodes:7,closure_edges:7},native_executed:false};
}