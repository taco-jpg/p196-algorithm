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
const B=JSON.parse(input.author_input.body).bodies,S=input.source.body,clean=s=>s.replace(/\s+/g,""),groups=[];const test=(name,fn)=>{try{if(!fn())throw Error("predicate false");groups.push({name,status:"PASS"})}catch(e){groups.push({name,status:"FAIL",error:String(e)})}};const fast=P.declaration(B.fast_inverse.body,"fastPrefixPredecessors_mem_iff"),adapter=P.declaration(S,"checked_rows"),age=P.declaration(S,"numeric_after_four_no_cut_prefix");
test("complete implicit-binder FastInverse statement",()=>clean(fast.type)==="{ps:ListNat}:s∈fastPrefixPredecessorsp↔s∈prefixPredecessorsp");
test("previously unexecuted original-to-fast membership transport",()=>adapter.proof.includes("(SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h")&&adapter.proof.includes("checkedRows_of_complete_enumeration"));
test("previously unexecuted SAME canonical age supplier and contradiction",()=>age.proof.includes("rankTree checked_rows checked_widths n hn t d L r hd hL hr")&&age.proof.includes("checkInitial_sound hc")&&age.proof.includes("rank_age_conflict t r ht hr3 htime"));
return{schema:"p196-O-eleven-focused-peer-result481",status:groups.every(x=>x.status==="PASS")?"PASS":"FAILED_PRESERVED",groups,scope:"One failed full-statement predicate plus two unexecuted tails; no successful comparisons replayed.",native:0,inverse:0,rank:0};