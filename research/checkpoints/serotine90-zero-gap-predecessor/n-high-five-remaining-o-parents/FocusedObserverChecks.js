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
const B=Object.fromEntries(input.bodies.map(x=>[x.label,x.body])),out=[];const test=(name,fn)=>{try{if(!fn())throw Error("predicate false");out.push({name,status:"PASS"})}catch(e){out.push({name,status:"FAIL",error:String(e)})}};
const d=P.declaration(B.selected_source,input.public_name),old=P.declaration(B.N_supplier_source,"n_one_one_two_two_high_parents"),cut=P.declaration(B.O_supplier_source,"numeric_after_four_no_cut_prefix"),h=P.declaration(B.selected_source,"age_five_clock");
test("old whole result exact prefix",()=>P.normalize(d.result).startsWith("("+P.normalize(old.result)+") ∧ ("));
test("cut arity/age and previously unexecuted exact calls",()=>cut.args.length===8&&P.normalize(cut.header).includes("(ht : 4 ≤ t)")&&B.selected_source.includes("n t hn (Nat.le_trans (by decide) ht) a m N M ha hm hM hWord")&&B.selected_source.includes("n (t-1) hn (age_five_clock t ht) a N ha (Nat.le_trans (by decide) hN8)"));
test("clock and previously unexecuted query counts",()=>P.normalize(h.result)==="4 ≤ t-1"&&(B.audit.match(/#print axioms/g)||[]).length===1&&(B.selected_source.match(/#print axioms/g)||[]).length===1);
return{schema:"p196-n-five-focused-observer481",status:out.every(x=>x.status==="PASS")?"PASS":"FAILURE_PRESERVED",groups:out,scope:"Only three failed whitespace predicates and their unexecuted tails; no successful model/inverse/public audit comparison rerun.",native:0};