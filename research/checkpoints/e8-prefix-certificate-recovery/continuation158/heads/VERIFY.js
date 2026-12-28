(function verifyHeads02Independent(I,G){
 const checks=[];const canon=x=>JSON.stringify(norm(x));function norm(x){return Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;}const same=(a,b)=>canon(a)===canon(b);
 function check(name,pass,detail){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
 const pinEqual=(a,b)=>["git_blob","sha256","bytes"].every(k=>a[k]===b[k]);
 const source=I.bodies[I.source.git_blob],old=I.bodies[I.old_source.git_blob];
 for(const e of I.manifest.files)check("full payload "+e.role,pinEqual(G.textPin(I.bodies[e.pin.git_blob]),e.pin),e.pin);
 const delta=JSON.parse(I.bodies[I.delta.git_blob]),api=JSON.parse(I.bodies[I.api.git_blob]),deps=JSON.parse(I.bodies[I.dependencies.git_blob]);
 let forward=old;
 for(let n=0;n<delta.regions.length;n++){const r=delta.regions[n];check("forward slice "+n,forward.slice(r.at_utf16_when_applied,r.at_utf16_when_applied+r.before.length)===r.before,r.label);forward=forward.slice(0,r.at_utf16_when_applied)+r.after+forward.slice(r.at_utf16_when_applied+r.before.length);}
 check("complete forward source",forward===source,I.source);
 let inverse=source;
 for(const r of [...delta.regions].reverse()){check("inverse slice "+r.label,inverse.slice(r.at_utf16_when_applied,r.at_utf16_when_applied+r.after.length)===r.after);inverse=inverse.slice(0,r.at_utf16_when_applied)+r.before+inverse.slice(r.at_utf16_when_applied+r.after.length);}
 check("complete inverse old source",inverse===old,I.old_source);
 function declarations(s){const starts=[...s.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];return starts.map((x,i)=>{const next=i+1<starts.length?starts[i+1].index:s.indexOf("#print axioms",x.index);const def=s.slice(x.index,next<0?s.length:next).trimEnd();const j=def.indexOf(" := by");if(j<0)throw Error("No proof boundary "+x[2]);return{name:x[2],private:!!x[1],header:def.slice(0,j),definition:def,start:x.index};});}
 const now=declarations(source),prior=declarations(old);
 check("seven theorem declarations",now.length===7&&prior.length===7,now.map(x=>x.name));
 check("three public exports",now.filter(x=>!x.private).length===3);
 const changed=[];
 for(let j=0;j<now.length;j++){const n=now[j],o=prior[j],record=api.declarations.find(x=>x.name===n.name);check("unchanged full type "+n.name,n.name===o.name&&n.header===o.header);check("exact independent declaration "+n.name,n.header===record.header&&n.definition===record.definition&&n.start===record.start_utf16);check("decl pins "+n.name,pinEqual(G.textPin(n.header),record.header_pin)&&pinEqual(G.textPin(n.definition),record.definition_pin));if(n.definition!==o.definition)changed.push(n.name);}
 check("exact four changed proofs",same(changed,delta.changed_declarations),changed);
 check("all pre-declaration content unchanged",source.slice(0,now[0].start)===old.slice(0,prior[0].start));
 check("no proof bypass syntax",!/(?:^|\s)(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)(?:\s|$)/m.test(source));
 for(const a of api.private_aliases){const t=I.bodies[a.source.git_blob];check("alias exact syntax "+a.token,source.slice(a.start_utf16,a.end_utf16)===a.definition);check("alias supplier exact full body "+a.token,t.includes(a.supplier_definition)&&a.supplier_definition.startsWith(a.supplier_header+" :="));check("alias supplier pins "+a.token,pinEqual(G.textPin(a.supplier_header),a.supplier_header_pin)&&pinEqual(G.textPin(a.supplier_definition),a.supplier_definition_pin));check("alias private target "+a.token,a.target.endsWith("."+a.supplier_header.match(/^private theorem ([A-Za-z0-9_]+)/)[1]));}
 for(const d of api.complete_supplier_declarations){const t=I.bodies[d.source.git_blob];check("supplier complete span "+d.qualified_name,t.slice(d.start_utf16,d.end_utf16)===d.definition&&t.slice(d.start_utf16,d.type_end_utf16)===d.header);check("supplier type/body pins "+d.qualified_name,pinEqual(G.textPin(d.header),d.header_pin)&&pinEqual(G.textPin(d.definition),d.definition_pin));}
 const required=JSON.parse(I.bodies[I.required.git_blob]),map=JSON.parse(I.bodies[I.actual_map.git_blob]),names=Object.keys(deps.complete_accepted_records);
 check("exact101 required membership",names.length===101&&same([...names].sort(),Object.keys(required.records).sort()));
 for(const n of names){check("accepted actual record "+n,same(deps.complete_accepted_records[n],map[n]));check("required exact record "+n,same(required.records[n],map[n]));}
 check("pending Seam retained",deps.pending_Seam.source.git_blob==="04b80472fd8a95540750b402ee73b41d583caea2"&&deps.pending_Seam.native_acceptance===null&&deps.pending_Seam.accepted_object===null);
 check("no input union claimed",deps.accepted_object_union_created===false);
 const diagnostics=[...I.bodies[I.log.git_blob].matchAll(/\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1]));
 const covered=new Set(delta.regions.flatMap(x=>x.diagnostic_lines));
 check("all actual error lines covered",diagnostics.every(n=>covered.has(n)),diagnostics);
 const tests={early_second:[],actual_head_step:[],head_lower:[],nine_entry:[],odd_head:[]};
 for(let z=0;z<=9;z++)for(let c=0;c<=1;c++)for(let q=0;q<=1;q++)for(let f=0;f<=1;f++){if(z+c>9)continue;const x=(z+1)%10+(z+c)%10,g=Math.floor((x+q)/10),Y=x%10+g;if(Y+f>9)continue;const v=(Y+1)%10+(Y+f)%10;tests.early_second.push({z,c,q,f,x,g,Y,v});if(v<3)throw Error("early scalar counterexample");}
 for(let v=3;v<=18;v++)for(let t=0;t<=1;t++){const y=v%10+Math.floor((v+t)/10);tests.actual_head_step.push({v,t,y});if(y<1)throw Error("positive head counterexample");}
 for(let y=1;y<=9;y++)for(let b=0;b<=1;b++){if(y+b>9)continue;const a=(y+1)%10+(y+b)%10;tests.head_lower.push({y,b,a});if(a<3)throw Error("head lower counterexample");}
 for(let b=0;b<=1;b++){const a=9+(9+b)%10;tests.nine_entry.push({b,a});if(a===18&&b!==0)throw Error("carry counterexample");}
 for(let y=0;y<=9;y++){const a=(y+1)%10+y%10;tests.odd_head.push({y,a});if(a%2!==1)throw Error("odd head counterexample");}
 for(const [name,rows]of Object.entries(tests))check("finite changed-proof audit "+name,true,{assignments:rows.length,rows});
 check("width2 terminal scan",api.actual_attachments.early_second.minimum_width===2&&9<8+2&&api.actual_attachments.early_second.successor_scan===10);
 check("width4 terminal scan",api.actual_attachments.nine_entry.minimum_width===4&&11<8+4&&api.actual_attachments.nine_entry.successor_scan===12);
 check("no width strengthening",api.public_types.every(x=>x.type.includes("ReturningRightCaps (304*k) R")));
 check("same full actual return",source.includes("(rightFrameAt u).highIn")&&source.includes("(rightFrameAt 7).highIn")&&!source.includes("EightBulkRotation.highIn"));
 return{schema:"p196.e8.heads-source02.root-independent-checks.v1",status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",check_count:checks.length,checks,diagnostic_lines:diagnostics,finite_evidence_only:true,no_native_invocation:true,source:I.source};
})
