function validateRepair(input, H) {
 const checks=[];const check=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};
 const {old,current,delta,coreText,standardList,uniform616,trailing627}=input;
 check("failed source pin",H.identity(old).sha256==="5fe6e631ff3f793959a070955af8818da781a83bb29d3f4e4968f76df59a7325");
 check("current source pin",H.identity(current).sha256==="567c25f926138a4eb689d61c98c3c5d0ff290ecc8dbb04ec9bd866e3f2ed651c");
 check("seven exact edits",delta.edits.length===7);
 let forward=old;for(const e of delta.edits){check("unique forward "+e.label,forward.split(e.old).length===2);forward=forward.replace(e.old,e.new);}check("whole forward exact",forward===current);
 let inverse=current;for(const e of delta.edits.slice().reverse()){check("unique inverse "+e.label,inverse.split(e.new).length===2);inverse=inverse.replace(e.new,e.old);}check("whole inverse exact",inverse===old);
 function declarations(s){const re=/^(?:(private )?(theorem|abbrev) (\w+)|macro "([^"]+)"|#print axioms |end )/gm;const ms=[...s.matchAll(re)],out=[];for(let i=0;i<ms.length;i++){const m=ms[i];if(!m[2]&&!m[4])continue;const v=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length).split("\n/--")[0].trimEnd()+"\n";const kind=m[2]||"macro";out.push({name:m[3]||m[4],kind,private:!!m[1],header:kind==="theorem"?v.split(":= by")[0].trimEnd()+" :=\n":v,complete_text:v,...H.identity(v)});}return out;}
 const before=declarations(old),after=declarations(current);check("all declaration names and order",JSON.stringify(before.map(x=>x.name))===JSON.stringify(after.map(x=>x.name)));
 const changed=[];for(let i=0;i<after.length;i++){check("header "+after[i].name,after[i].header===before[i].header);check("visibility "+after[i].name,after[i].private===before[i].private);if(after[i].complete_text!==before[i].complete_text)changed.push(after[i].name);}
 check("exact three existing bodies changed",JSON.stringify(changed)===JSON.stringify(["phase53_last_bounds","preceding_source_rows","phase52_complete_target_pairs"]));
 for(const p of ["import ","open ","set_option ","#print axioms ","namespace ","end "])check("literal "+p,JSON.stringify(old.split("\n").filter(x=>x.startsWith(p)))===JSON.stringify(current.split("\n").filter(x=>x.startsWith(p))));
 check("four theorem bodies",after.filter(x=>x.kind==="theorem").length===4);check("three predicates",after.filter(x=>x.kind==="abbrev").length===3);check("one pure alias",after.filter(x=>x.kind==="macro").length===1);
 check("two audit lines",(current.match(/^#print axioms /gm)||[]).length===2);
 check("physical wrapper literal",after.find(x=>x.name==="returning_phase43_three_target_pairs").complete_text===before.find(x=>x.name==="returning_phase43_three_target_pairs").complete_text);
 check("no placeholders",!/(^|\W)(sorry|admit|axiom)(\W|$)/.test(current));
 check("obsolete API absent",!current.includes("List.append_right_cancel"));check("one replacement call",current.split("List.append_inj_left'").length===2);
 check("old abstract row-goal tactic removed",!current.includes("simp only [TargetPrecedingRows]"));
 check("nil membership normalized",current.includes("[List.mem_cons,List.not_mem_nil,or_false]"));
 let stack=[];const closes={")":"(","]":"[","⟩":"⟨"};let balanced=true;for(let i=0;i<current.length;i++){const c=current[i];if("([⟨".includes(c))stack.push(c);else if(")]⟩".includes(c)){if(stack.pop()!==closes[c])balanced=false;}}check("all source delimiters balanced",balanced&&stack.length===0);
 const models=[];for(let g=0;g<=18;g++)for(let c=0;c<=1;c++)for(let t=0;t<=1;t++){const q=Math.floor((g+c)/10),j=q===0?12:16,y=q===0?5:14,a=(g+c)%10+(g+1)%10,e=Math.floor((a+t)/10),s=(y+e)%10+(a+Math.floor((y+1)/10))%10;const premises=a<=18&&s>=9;const row=j===12?((g===1&&c===1)||[2,3].includes(g)||(g===4&&c===0)||[6,7,8].includes(g)||(g===9&&c===0)):((g===11&&c===1)||[12,13,16,17,18].includes(g));check("bounded scalar "+[g,c,t].join("/"),!premises||row);models.push({g,c,t,j,a,e,s,premises,row});}
 check("exact defining append API",standardList.includes("theorem append_inj_left' (h : s₁ ++ t₁ = s₂ ++ t₂) (hl : length t₁ = length t₂) : s₁ = s₂ :="));
 const core=JSON.parse(coreText);check("accepted authority627",core.accepted_count===627);check("exact core pin",H.identity(coreText).sha256==="acec0d9ccfe133b9ed33e03aaf939a7deb3dc392b9c9379c54d4ee656e572e3f");
 const suffixes=["RootEightPhaseFortyThreeThreeTrailingPairs","RootEightPhaseFiftyOneFiftyThreeComplete","DomainCertificate"];const tuples=core.pairs.map((x,i)=>({ordinal:i+1,...x})).filter(x=>suffixes.some(s=>x.module.endsWith("."+s)));check("three exact supplier tuples",tuples.length===3);
 check("accepted trailing source",tuples.find(x=>x.module.endsWith(".RootEightPhaseFortyThreeThreeTrailingPairs")).source_sha256===H.identity(trailing627).sha256);
 check("accepted uniform source",tuples.find(x=>x.module.endsWith(".RootEightPhaseFiftyOneFiftyThreeComplete")).source_sha256===H.identity(uniform616).sha256);
 check("current subject unaccepted",!core.pairs.some(x=>x.module.endsWith(".RootEightPhaseFortyThreeThreeTargetPairs")));
 check("exact standard full source",H.identity(standardList).sha256==="2c527a7b8bae9c624deda318fa2074f7713cf634fbc5dcb1f43e66a4958ed7fc");
 for(const s of ["@[simp] theorem not_mem_nil {a : α} : ¬ a ∈ [] := nofun","@[simp] theorem mem_cons : a ∈ (b :: l) ↔ a = b ∨ a ∈ l :=","or_false, and_imp, List.cons_ne_nil]"])check("standard literal "+s,standardList.includes(s));
 for(const s of ["have hh := List.append_cancel_right he","exact ⟨hf,hr,(List.append_cancel_right hw).symm⟩"])check("accepted cancellation call "+s,uniform616.includes(s));
 return {checks,total_checks:checks.length,all_pass:checks.every(x=>x.pass),before,after,changed,tuples,models,scalar_premise_models:models.filter(x=>x.premises).length,native_actions:0};
}
