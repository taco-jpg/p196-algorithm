function(){
 const s=load("actual196AZeroNineRunBody"),p=load("actual196AZeroNineRunProvenance"),a=load("actual196AZeroNineRunAuthorAudit"),map=load("actual196AZeroMinimumRootClosureMap"),pin=eval("("+load("rootTextPinsFastHelper")+")"),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pineq=(a,b)=>["blob","sha256","bytes"].every(k=>a[k]===b[k]),out=[];
 const ck=(name,pass,evidence)=>{out.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
 ck("complete-source-pin",pineq(pin(s),p.source)&&pineq(pin(s),load("actual196AZeroNineRunPins")),pin(s));
 const starts=[...s.matchAll(/^(private )?(theorem|def)\s+([A-Za-z0-9_]+)/gm)],decl=starts.map((x,j)=>{const span=s.slice(x.index,starts[j+1]?.index??s.length),at=span.indexOf(":=");if(at<0)throw Error("Assignment "+x[3]);return {name:x[3],kind:x[2],private:!!x[1],header:span.slice(0,at).trimEnd()};});
 ck("declaration-inventory",decl.length===28&&decl.filter(x=>x.kind==="theorem").length===27&&decl.filter(x=>x.kind==="def").length===1,{theorems:27,definitions:1});
 for(const x of a.declarations){const d=decl.find(y=>y.name===x.name);ck("declaration:"+x.name,d?.kind===x.kind&&d.private===x.private&&d.header===x.header&&pin(d.header).sha256===x.header_sha256,{kind:d?.kind,private:d?.private,header_sha256:x.header_sha256});}
 const endpoints=[...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),imports=[...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]),opts=[...s.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]);
 ck("four-exact-public-contracts",eq(endpoints,p.public_contracts.map(x=>x.name))&&endpoints.length===4&&p.public_contracts.every(x=>decl.find(d=>d.name===x.name)?.header===x.header),endpoints);
 ck("exact-import-and-source-options",eq(imports,p.exact_dependency_closure.direct_imports)&&eq(opts,["autoImplicit false","Elab.async false","maxRecDepth 100000"]),{imports,options:opts});
 const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no-proof-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(code),"Only kernel-backed decide for two fixed existing W3 data lookups; no placeholders or custom axioms.");
 ck("same-complete-historical-closure",pineq(p.exact_dependency_closure.unchanged_manifest,load("actual196AZeroMinimumClosureDeltaPins"))&&pineq(a.closure.manifest,load("actual196AZeroMinimumClosureDeltaPins"))&&Object.keys(map).length===136,"Exact Root-reviewed minimum closure reused; no new historical input identities.");
 const byBlob=Object.fromEntries(Object.entries(map).map(([module,x])=>[x.source_pin.blob,{module,...x}]));
 for(const x of a.defining_bodies){const body=load(x.key+"Body"),row=byBlob[x.blob];ck("defining-source:"+x.key,typeof body==="string"&&pineq(pin(body),x)&&row&&pineq(row.source_pin,x),{module:row?.module,pin:{blob:x.blob,sha256:x.sha256,bytes:x.bytes}});}
 for(const x of a.exact_API_excerpts){const body=load(x.source_key+"Body");ck("API:"+x.source_key+"/"+x.name,pineq(pin(body),x.source_pin)&&body.slice(x.character_offset,x.character_offset+x.body.length)===x.body&&pin(x.body).sha256===x.excerpt_sha256&&pin(x.body).bytes===x.excerpt_bytes&&pin(body.slice(0,x.character_offset)).bytes===x.utf8_byte_offset,{source:x.source_pin,excerpt_sha256:x.excerpt_sha256,bytes:x.excerpt_bytes});}
 ck("all-API-bodies-bound",a.exact_API_excerpts.length===35&&a.defining_bodies.length===17,{APIs:35,bodies:17});
 const seen=new Set(),edges=[];function visit(n){if(seen.has(n))return;const v=map[n];if(!v)throw Error("Missing closure "+n);seen.add(n);for(const to of v.imports.filter(x=>x.startsWith("P196."))){edges.push({from:n,to});visit(to);}}imports.forEach(visit);
 ck("complete-import-closure",seen.size===136&&edges.length===226&&Object.keys(map).every(n=>seen.has(n)),{modules:136,edges:226});
 function span(x,n){const at=x.indexOf("private theorem "+n),rest=x.slice(at),next=/\n(?:private )?(?:theorem|def) /.exec(rest);return rest.slice(0,next?.index??rest.length).replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();}
 for(const x of a.reused_private_extractors){const now=span(s,x.name),old=span(load("actual196AZeroMinimumBody"),x.name),q=pin(now);ck("exact-reused-private:"+x.name,now===old&&q.sha256===x.body_sha256&&q.bytes===x.body_bytes,q);}
 const data=[];for(let j=0;j<3;j++){const body=load("actual196AZeroNineRunW3_"+j+"Body"),q=pin(body),row=byBlob[q.blob];ck("old-W3-source:"+j,pineq(q,a.existing_W3_observation.source_pins[j])&&row&&pineq(q,row.source_pin),{module:row?.module,pin:q});data.push(...[...body.matchAll(/\.node\s+(\d+)\s+\d+/g)].map(x=>Number(x[1])));}
 const codeWord=w=>w.reduce((n,d)=>19*n+d,1),set=new Set(data);
 ck("exact-existing-W3-key-set",data.length===4194&&set.size===4194&&!set.has(codeWord([16,0,0]))&&!set.has(codeWord([14,5,0]))&&set.has(codeWord([16,9,9])),{literal_keys:4194,absent_codes:[codeWord([16,0,0]),codeWord([14,5,0])],present_code:codeWord([16,9,9]),presence_does_not_prove_actual_occurrence:true});
 const scalar={method:"Independent exhaustive bounded arithmetic checks of the source's local equations; not a Lean proof or orbit search.",return_pair:[],entry:[],nine_step:[],return_after_nine:[],delay:[]};
 for(let x=0;x<=18;x++)for(let y=0;y<=18;y++)for(let r1=0;r1<=1;r1++)for(let r2=0;r2<=1;r2++){
  const l1=Math.floor(x/10),l2=Math.floor((y+l1)/10),A=2*x+r1-10*l1,B=2*y+l1+r2-10*(l2+r1);
  if(Math.floor((x+r1)/10)!==0||r1!==Math.floor((y+r2)/10)||![5,14].includes(A)||![5,14].includes(B))continue;
  const expected=A===5?(B===5?[2,12]:[2,17]):(B===5?[7,2]:[7,7]);scalar.return_pair.push({x,y,r1,r2,l1,l2,A,B,valid:x===expected[0]&&y===expected[1]});
 }
 for(let A=0;A<=18;A++)for(let B=0;B<=18;B++)for(let C=0;C<=18;C++)for(let r1=0;r1<=1;r1++)for(let r2=0;r2<=1;r2++)for(let r3=0;r3<=1;r3++){
  const l1=Math.floor(A/10),l2=Math.floor((B+l1)/10),l3=Math.floor((C+l2)/10);
  if(Math.floor((A+r1)/10)!==1||Math.floor((B+r2)/10)!==r1||Math.floor((C+r3)/10)!==r2||7+10*l1!==A+1||7+10*(l2+1)!==B+A+l1+r1||10*(l3+r1)!==C+B+l2+r2)continue;
  scalar.entry.push({A,B,C,l1,l2,l3,r1,r2,r3,valid:A===16&&((B===0&&C===0)||(B===9&&l2===1&&r1===1&&r2===1))});
 }
 for(let q=0;q<=18;q++)for(let r=0;r<=1;r++)for(let rnext=0;rnext<=1;rnext++){
  const low=Math.floor((q+1)/10),prevHigh=Math.floor((9+r)/10),currentHigh=Math.floor((q+rnext)/10),emission=q+9+1+r-10*(low+1);
  if(prevHigh!==1||currentHigh!==r)continue;
  if(emission===0)scalar.nine_step.push({q,r,rnext,low,valid:q===9&&r===1&&rnext===1&&low===1});
  if([2,7].includes(emission))scalar.return_after_nine.push({q,r,rnext,low,emission,valid:q===emission+9&&low===1});
 }
 for(const q of [11,16])for(let next=0;next<=18;next++)for(let low=0;low<=1;low++)for(let high=0;high<=1;high++){const delayed=(q+high)%10,emitted=(next+low)%10+delayed;scalar.delay.push({q,next,low,high,delayed,emitted,valid:q===11?emitted<=11:emitted>=6});}
 for(const[name,count]of [["return_pair",4],["entry",3],["nine_step",1],["return_after_nine",4],["delay",152]])ck("scalar:"+name,scalar[name].length===count&&scalar[name].every(x=>x.valid),{satisfying_cases:scalar[name].length});
 store("actual196AZeroNineRunRootScalar",scalar);
 ck("same-clock-history-explicit",s.includes("ZeroGapASecondActual.previous_columns t N f")&&s.includes("ZeroGapASecondActual.previous_columns (t - 1) N g")&&s.includes("actual_return_fourteens (t - 2) (L - 1) m a b f")&&s.includes("actual_zero_run_predecessor (t - 2) (N - 1) m h"),"Actual witnesses are obtained consecutively; wrapper times t,t-1,t-2,t-3,t-4.");
 ck("physical-delay-not-free-witness",s.includes("have he := folded_emission_overflow q K (i + 1) hi hg")&&s.includes("have hd := folded_delay_update q K i (by omega) ha.2.2.2.1")&&s.includes("rw [hd] at he"),"Delayed digit is tied to the same q and actual high carry.");
 ck("all-unbounded-gap-inductions-retained",s.includes("induction n with")&&s.includes("apply overflow_zero_after_nine q K (n + 1 + 1)")&&s.includes("even_prefix_ports qg N (m + 3)"),"Uniform induction, not a finite list of gap lengths.");
 ck("reflection-coverage-and-first-hit-scope",s.includes("(hcover : N ≤ 2 * m + 10)")&&s.includes("(hsmall : L ≤ 2 * m + 11)")&&s.includes("(hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))")&&s.includes("hfirst (t - 2) (by omega) hpal"),"Only three smallest widths are excluded; larger interior stays open.");
 return out;
}
