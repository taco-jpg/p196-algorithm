const P=(function sourceParts478(){
 const parse=(segment,label)=>{
  const z=segment.indexOf(":=");if(z<0)throw Error("Missing proof separator:"+label);
  const type=segment.slice(0,z).trim(),proof=segment.slice(z+2).trim();
  let depth=0,colon=-1;for(let i=0;i<type.length;i++){if(type[i]==="(")depth++;else if(type[i]===")")depth--;else if(type[i]===":"&&depth===0){colon=i;break;}}
  if(colon<0)throw Error("Missing result colon:"+label);
  const header=type.slice(0,colon).trim(),result=type.slice(colon+1).trim(),args=[];
  let start=-1;depth=0;for(let i=0;i<header.length;i++){if(header[i]==="("){if(depth===0)start=i;depth++;}else if(header[i]===")"){depth--;if(depth===0){const b=header.slice(start+1,i),c=b.indexOf(":");if(c>=0)args.push(...b.slice(0,c).trim().split(/\s+/));}}}
  return{type,header,result,proof,args};
 };
 const declaration=(s,name)=>{
  const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);if(!m)throw Error("Missing declaration:"+name);
  const tail=s.slice(m.index+m[0].length),end=tail.search(/^(?:private )?(?:theorem|def|abbrev) |^#print |^end /m);
  const rest=(end<0?tail:tail.slice(0,end)).trim().replace(/\/--[\s\S]*?--?\/\s*$/,"").trim();
  return {...parse(rest,name),declaration:m[0]+" "+rest};
 };
 const examples=s=>[...s.matchAll(/^example\b/gm)].map((m,i,all)=>{const end=all[i+1]?.index??s.indexOf("#print",m.index);return parse(s.slice(m.index+7,end<0?s.length:end).trim(),"example"+i);});
 const balanced=s=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))stack.push(c);else if(Object.hasOwn(pairs,c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;};
 return{declaration,examples,balanced,normalize:s=>s.replace(/\s+/g," ").trim()};
})();

const B=Object.fromEntries(input.bodies.map(x=>[x.label,x.body]));
const out=[],stats={}; const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const assert=(x,m)=>{if(!x)throw Error(m)};
const check=(name,fn)=>{try{fn();out.push({name,status:"PASS"})}catch(e){out.push({name,status:"FAIL",error:String(e)})}};
const d=P.declaration(B.selected_source,input.public_name),a=P.examples(B.audit)[0],
old=P.declaration(B.N_supplier_source,"n_one_one_two_two_high_parents"),
cut=P.declaration(B.O_supplier_source,"numeric_after_four_no_cut_prefix");
const start=B.O_supplier_source.indexOf("def cutRoots"),end=B.O_supplier_source.indexOf("\n\n",start);
const cuts=JSON.parse(B.O_supplier_source.slice(start,end).split(":=")[1].trim());
const projection=JSON.parse(B.saved_projection),refinement=JSON.parse(B.refinement);
check("public full12 and full imported audit",()=>{
 assert(same(d.args,input.expected_args)&&d.args.length===12,"public arguments");
 assert(P.examples(B.audit).length===1&&same(a.args,d.args),"audit arguments");
 assert(P.normalize(a.header)===P.normalize(d.header)&&P.normalize(a.result)===P.normalize(d.result),"full type");
});
check("only age premise changes; whole original result retained",()=>{
 assert(P.normalize(d.header)===P.normalize(old.header.replace("(ht : 1 ≤ t)","(ht : 5 ≤ t)")),"age header");
 assert(P.normalize(d.result).startsWith("("+P.normalize(old.result)+") ∧ ("),"old complete result");
});
check("exact source suppliers and same-row calls",()=>{
 assert(cut.args.length===8&&P.normalize(cut.header).includes("(ht : 4 ≤ t)"),"cut arity/age");
 assert(B.selected_source.includes("n t hn (Nat.le_trans (by decide) ht) a m N M ha hm hM hWord"),"old SAME call");
 assert(B.selected_source.includes("n (t-1) hn (age_five_clock t ht) a N ha (Nat.le_trans (by decide) hN8)"),"cut SAME call");
});
check("two bounded helpers and zero public omega sites",()=>{
 const h=P.declaration(B.selected_source,"age_five_clock"),f=P.declaration(B.selected_source,"five_remaining");
 assert(h.args.length===2&&f.args.length===8,"helper arities with proof arguments");
 assert(!/\bomega\b/.test(d.proof),"public omega");
 assert(!/\b(sorry|admit|unsafe|native_decide)\b/.test(B.selected_source+"\n"+B.audit),"prohibited tokens");
 assert((B.selected_source.match(/private theorem/g)||[]).length===2,"helper count");
});
check("complete preventive text inverse and unchanged public type",()=>{
 let x=B.first_source;
 for(const e of refinement.stages){assert(x===e.before,"stage input");assert(x.split(e.old).length-1===1,"unique old");x=x.replace(e.old,e.replacement);assert(x===e.after,"stage output")}
 assert(x===B.selected_source,"selected final");
 for(const e of [...refinement.stages].reverse()){assert(x.split(e.replacement).length-1===1,"unique new");x=x.replace(e.replacement,e.old);assert(x===e.before,"reverse stage")}
 assert(x===B.first_source,"original recovered");
 const first=P.declaration(B.first_source,input.public_name);
 assert(P.normalize(first.type)===P.normalize(d.type),"public type unchanged");
});
check("finite word-shape model matches all16 saved candidates",()=>{
 const model=[];
 for(const y of[8,9])for(const a of[0,9])for(const b of[2,11])for(const c of[0,9])for(const d of[8,9,17,18]){
 const hAB=(a===0&&(b===2||b===11))||(a===9&&b===11);
 const hCD=(c===0&&((y===8&&(d===8||d===17))||(y===9&&(d===9||d===18))))||(b===11&&c===9&&((y===8&&d===17)||(y===9&&d===18)));
 stats.bounded_assignments=(stats.bounded_assignments||0)+1;
 if(hAB&&hCD)model.push({tail:y,word:[10,a,b,c,d]});
 }
 stats.model=model;
 const sort=x=>x.map(w=>w.join(",")).sort();
 assert(model.length===16&&same(sort(model.map(x=>x.word)),sort(projection.selected.map(x=>x.word))),"shape relation");
});
check("eleven literal cuts leave exactly five correlated words",()=>{
 const sort=x=>x.map(w=>w.join(",")).sort();
 assert(cuts.length===11&&same(sort(cuts),sort(projection.selected.filter(x=>x.rank!==null).map(x=>x.word))),"literal cuts");
 const set=new Set(cuts.map(x=>x.join(","))),remaining=stats.model.filter(x=>!set.has(x.word.join(",")));
 assert(remaining.length===5&&same(sort(remaining.map(x=>x.word)),sort(input.scope.surviving_words)),"five remaining");
 assert(remaining.filter(x=>x.tail===8).length===2&&remaining.filter(x=>x.tail===9).length===3,"tail correlation");
 stats.remaining=remaining;
});
check("audit query and exact age-five clock",()=>{
 const h=P.declaration(B.selected_source,"age_five_clock");
 assert(P.normalize(h.result)==="4 ≤ t-1","clock");
 assert((B.audit.match(/#print axioms/g)||[]).length===1,"audit axiom query");
 assert((B.selected_source.match(/#print axioms/g)||[]).length===1,"source axiom query");
});
return{schema:"p196-n-five-source-checks481",status:out.every(x=>x.status==="PASS")?"PASS":"FAILED_OBSERVATIONS_PRESERVED",invocation:1,groups:out,stats,native_execution:0,qualification:"Source/type/finite-word checks only. No Lean acceptance or inverse/rank execution."};