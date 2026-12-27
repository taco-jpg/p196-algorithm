(function verifyFourHeadComposition(input,G,P){
 const {source,api,dependencies:d,providers,evidence}=input,checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,ok,detail)=>{checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);};
 for(const [role,file]of Object.entries({source,...providers,...evidence}))check("complete text identity "+role,eq(G.textPin(file.text),file.pin),file.pin);
 const own=P.declarations(source.text);
 check("exact three complete public declarations",eq(own,api.declarations)&&own.length===3&&own.every(x=>!x.private&&x.kind==="theorem"),own.map(x=>x.name));
 check("exact two imports",eq([...source.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),api.imports)&&api.imports.length===2,api.imports);
 check("exact four source options",eq([...source.text.matchAll(/^set_option .+$/gm)].map(x=>x[0]),api.options)&&api.options.length===4,api.options);
 check("exact three print selectors",eq([...source.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>api.namespace+"."+x[1]),api.printed_endpoints),api.printed_endpoints);
 check("no new private accessors",api.private_aliases.length===0&&!source.text.includes("Lean.mkPrivateNameCore"),0);
 check("single matching namespace",source.text.match(/^namespace /gm).length===1&&source.text.trimEnd().endsWith("end "+api.namespace),api.namespace);
 check("no proof bypass",!/(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z_]|$)/m.test(P.mask(source.text).replace(/^#print axioms .*$/gm,"")),"No bypass outside comments/prints");
 for(const x of own){check("own exact header "+x.name,source.text.slice(x.start_utf16,x.type_end_utf16)===x.header&&eq(G.textPin(x.header),x.header_pin),x.header_pin);check("own exact complete body "+x.name,source.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);}
 for(const x of api.complete_supplier_declarations){const f=providers[x.role];check("supplier full source "+x.qualified_name,eq(f.pin,x.source),x.source);check("supplier exact header "+x.qualified_name,f.text.slice(x.start_utf16,x.type_end_utf16)===x.header&&eq(G.textPin(x.header),x.header_pin),x.header_pin);check("supplier exact complete declaration "+x.qualified_name,f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);}
 const old=JSON.parse(evidence.prior_record_authority.text);
 check("102 original accepted records",Object.keys(d.original622_records).length===102&&d.original622_count===102,102);
 for(const[m,r]of Object.entries(d.original622_records)){check("unchanged full original record "+m,eq(r,old.original622_records[m]),r.source_sha256);check("original exact import list "+m,eq(r.imports,d.logical_modules[m].imports),r.imports);}
 const pos=Object.fromEntries(d.logical_order.map((m,i)=>[m,i]));
 check("complete136 logical closure",Object.keys(d.logical_modules).length===136&&d.logical_order.length===136&&new Set(d.logical_order).size===136,136);
 for(const[m,r]of Object.entries(d.logical_modules))for(const child of r.imports){if(d.toolchain_imports.includes(child)){check("fixed toolchain import "+m+" -> "+child,child==="Std"||child==="Lean.PrivateName",child);continue;}check("ordered full dependency "+m+" -> "+child,pos[child]!==undefined&&pos[child]<pos[m],{module_position:pos[m],dependency_position:pos[child]});}
 check("exact26 pending providers",d.pending_suppliers.length===26&&d.pending_provider_count===26,26);
 for(const r of d.pending_suppliers){const f=Object.values(providers).find(f=>eq(f.pin,r.source));check("complete pending provider body "+r.module,!!f,r.source);check("pending actual source imports "+r.module,eq([...f.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),r.imports),r.imports);}
 for(const[role,f]of Object.entries(providers)){const current=Object.entries(d.logical_modules).find(([m,r])=>r.source?.git_blob===f.pin.git_blob),original=Object.entries(d.original622_records).find(([m,r])=>r.source_sha256===f.pin.sha256),historical=role==="fouredge"&&eq(f.pin,d.selected_fouredge_repair.historical_failed_source);check("full provider bound in logical history "+role,!!current||!!original||historical,{current_module:current?.[0],original_module:original?.[0],historical_failed:historical});}
 const comp=JSON.parse(evidence.fouredge_compatibility.text),before=P.declarations(providers.fouredge.text),after=P.declarations(providers.fouredge_repair.text);
 check("current reviewed FourEdge selection",eq(d.selected_fouredge_repair.source,providers.fouredge_repair.pin)&&eq(d.selected_fouredge_repair.source_interface_compatibility,evidence.fouredge_compatibility.pin),d.selected_fouredge_repair);
 check("historical FourEdge failure retained",eq(comp.historical_failed_source,providers.fouredge.pin)&&eq(comp.selected_repaired_source,providers.fouredge_repair.pin),comp.status);
 check("unchanged13 FourEdge declaration headers",before.length===13&&after.length===13&&before.every((x,i)=>x.header===after[i].header),13);
 check("unchanged9 complete FourEdge macros",comp.macros.length===9&&comp.macros.every(x=>x.historical.text===x.current.text&&providers.fouredge.text.slice(x.historical.start_utf16,x.historical.end_utf16)===x.historical.text&&providers.fouredge_repair.text.slice(x.current.start_utf16,x.current.end_utf16)===x.current.text),9);
 check("all22 command interfaces preserved",before.length+comp.macros.length===22&&comp.all22_command_headers_preserved===true&&comp.other21_complete_commands_unchanged===true,22);
 check("exact one proof-only FourEdge change",before.filter((x,i)=>x.definition!==after[i].definition).length===1,1);
 check("old combined source remains unchanged",eq(providers.combined.pin,old.targets[0].source),providers.combined.pin);
 const head=JSON.parse(evidence.head_dependencies.text);for(const[m,r]of Object.entries(head.original622_records))check("head foundation original record included exactly "+m,eq(r,d.original622_records[m]),r.source_sha256);
 const first=own[0].definition;
 check("same right-anchor provider arguments",first.includes("k R hk h 2 n hn hanchor hrun"),"Identical k/R/return/anchor/interval");
 check("same accepted exact-nine provider arguments",first.includes("k R hk h 2 n hn (by omega) hrun nine"),"Identical actual interval and derived nine");
 check("exact low scan at11",first.includes("exact_profile.1.2.1")&&first.includes("(rightFrameAt 7).lowIn 11=0"),"Actual L7(11)");
 check("first actual eighteen at10",first.includes("cell (fullRow k R 8) 10=18")&&first.includes("using hrun 0"),"Original interval i=0");
 check("same nine-entry oddness invocation",first.includes("k R hk h (by omega) nine low first"),"All three supplied actual premises");
 check("four heads without extra residue premise",own[1].header.includes("8=3 ∨")&&own[1].header.includes("8=5 ∨")&&own[1].header.includes("8=11 ∨")&&own[1].header.includes("8=13")&&!own[1].header.includes("d :")&&!own[1].header.includes("heven")&&!own[1].header.includes("hodd"),own[1].header_pin);
 check("arbitrary margin remains explicit",own[2].header.includes("3≤r ∨")&&own[2].header.includes("r=2 ∧"),own[2].header_pin);
 check("no occurrence or accepted map union",api.scope.interval_occurrence_claim===false&&d.runtime_input_map===null&&d.accepted_object_union_created===false&&api.native_acceptance===false,d.status);
 return checks;
})
