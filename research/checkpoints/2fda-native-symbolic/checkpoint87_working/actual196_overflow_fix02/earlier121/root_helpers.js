function(){
 const pin=eval("("+load("rootTextPinsFastHelper")+")"),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),a=load("actual196OverflowEarlier121Body"),b=load("actual196Earlier121Fix01Body"),d=load("actual196Earlier121Fix01Delta"),p=load("actual196Earlier121Fix01Provenance"),auth=load("actual196Earlier121Fix01AuthorAudit"),checks=[];
 const ck=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);},pineq=(x,y)=>["blob","sha256","bytes"].every(k=>x[k]===y[k]);
 ck("original-source",pineq(pin(a),d.baseline)&&pineq(pin(a),p.original_source),pin(a));
 ck("successor-source",pineq(pin(b),d.successor)&&pineq(pin(b),p.source),pin(b));
 ck("original-failure",pineq(load("actual196Fix01OriginalFailedLogPins"),p.original_failure.log)&&pineq(load("actual196Fix01OriginalFailedBuildPins"),p.original_failure.strict_stage)&&p.original_failure.run===51898043428&&p.original_failure.report_commit==="977e91c811366906458d513a7aedc5d424def0ac",p.original_failure.log);
 const log=load("actual196Fix01OriginalFailedLogBody"),lines=[...log.matchAll(/Actual196OverflowEarlier121\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1]));
 ck("exact-four-observed-diagnostics",same(lines,[43,52,89,230]),lines);
 let current=a,edits=[];for(const g of d.groups){const at=current.indexOf(g.old);ck("unique-original-edit:"+g.id,at>=0&&current.indexOf(g.old,at+g.old.length)<0&&at===g.forward_character_offset,{offset:at});ck("exact-snippets:"+g.id,pineq(pin(g.old),g.original_snippet_pin)&&pineq(pin(g.replacement),g.replacement_snippet_pin),{old:g.original_snippet_pin,new:g.replacement_snippet_pin});edits.push({g,at});current=current.slice(0,at)+g.replacement+current.slice(at+g.old.length);}
 ck("whole-forward-delta",current===b&&pin(b).bytes-pin(a).bytes===210&&edits.length===4,{groups:4,byte_delta:210});
 for(const{g,at}of edits.reverse()){ck("reverse-slice:"+g.id,current.slice(at,at+g.replacement.length)===g.replacement,{offset:at});current=current.slice(0,at)+g.old+current.slice(at+g.replacement.length);}
 ck("whole-positional-reverse",current===a,"Every other source byte preserved.");
 function decl(body){const starts=[...body.matchAll(/^(?:private )?(theorem|def) ([A-Za-z0-9_']+)\b/gm)];return starts.map((x,j)=>{const end=j+1<starts.length?starts[j+1].index:body.indexOf("\n#print axioms",x.index),s=body.slice(x.index,end<0?body.length:end),stop=s.indexOf(":=");if(stop<0)throw Error("Declaration body "+x[2]);return {kind:x[1],name:x[2],header:s.slice(0,stop),span:s};});}
 const da=decl(a),db=decl(b);ck("declaration-counts",da.length===11&&db.length===11&&da.filter(x=>x.kind==="theorem").length===9&&da.filter(x=>x.kind==="def").length===2,{theorems:9,definitions:2});
 const changed=new Set(d.groups.map(x=>x.declaration));
 for(let i=0;i<da.length;i++){ck("header:"+da[i].name,da[i].name===db[i].name&&da[i].kind===db[i].kind&&da[i].header===db[i].header,pin(da[i].header));ck("body-scope:"+da[i].name,changed.has(da[i].name)?da[i].span!==db[i].span:da[i].span===db[i].span,{changed:changed.has(da[i].name)});}
 const endpoints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 ck("same-three-endpoints",same(endpoints(a),endpoints(b))&&endpoints(b).length===3,endpoints(b));
 const structural=s=>s.split("\n").filter(x=>/^(import|namespace|end |set_option)/.test(x));
 ck("imports-options-namespace",same(structural(a),structural(b)),structural(b));
 const code=b.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no-proof-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(code),"No new axiom, placeholder, native decision, or unsafe implementation.");
 ck("accepted-two-input-bindings",pineq(p.accepted_dependencies.registry,load("actual196Accepted2RegistryPins"))&&pineq(p.accepted_dependencies.metadata,load("actual196Accepted2MetadataPins"))&&pineq(p.accepted_dependencies.root_image_admission,load("actual196ImageOriginalRootAdmissionPins")),{registry:p.accepted_dependencies.registry,image_admission:p.accepted_dependencies.root_image_admission});
 const bodies={"8a865176625283648a8a20dd2411ed77670eb0a2":load("actual196FoundationBody"),"80fd97fde6ff8cc5f1bef37124a1b908719d385f":load("actual196ImageFix01Body")};
 for(const[blob,s]of Object.entries(bodies))ck("full-api-source:"+blob,pin(s).blob===blob,pin(s));
 for(const x of auth.defining_api_excerpts){const s=bodies[x.defining_source.blob];ck("defining-api:"+x.name,typeof s==="string"&&pineq(pin(s),x.defining_source)&&s.slice(x.character_start,x.character_end)===x.exact_excerpt&&pineq(pin(x.exact_excerpt),x.excerpt_pin),{source:x.defining_source,excerpt:x.excerpt_pin});}
 const rootCarry=auth.defining_api_excerpts.find(x=>x.name==="private theorem root_carries").exact_excerpt;
 ck("first-repair-uses-accepted-pattern",rootCarry.includes("rw [hq, show carry q 0 = 0 by rfl]")&&b.includes("rw [hq, show carry q 0 = 0 by rfl]"),"Identical accepted initial-carry normalization.");
 ck("second-repair-exposes-existing-conjunct",b.includes("have hpos := ha.1")&&auth.defining_api_excerpts.find(x=>x.name==="def Admissible (").exact_excerpt.includes("0 < L ∧"),"Positive width, together with not 2 ≤ L, forces L = 1.");
 ck("third-repair-direct-value-shift",b.includes("simpa only [Nat.zero_add, ← Nat.mul_assoc] using hfull")&&b.includes("rw [hshift, hzero, hfirst] at hfull"),"Nested value shift gives 0 + 10*(0+10*x) = 100*x with the same x.");
 ck("fourth-repair-whole-function",b.includes("have hcolumns : nextColumns q L = columnSum (output q) L := by\n        funext i\n        simp only [nextColumns, hc, if_true]\n      simpa only [hw, hcolumns] using hoverQ"),"The same no-overflow function and width are rewritten inside the same carry witness.");
 ck("no-new-theorem-hypotheses-or-time-shift",db.find(x=>x.name==="actual196_two_step_overflow_divisibility").header===da.find(x=>x.name==="actual196_two_step_overflow_divisibility").header,"Same actual times k, k+1, k+2; same canonical word, even width, palindrome and overflowing successor hypotheses.");
 ck("new-run-required-old-evidence-excluded",p.proof_invocations===0&&p.new_admissions===0&&p.original_failure.earlier121_complete_triples===0&&p.future_gate_boundary.image_is_input_only===true,"Original failed prints containing sorryAx do not establish any result; accepted Image is input only.");
 return checks;
}
