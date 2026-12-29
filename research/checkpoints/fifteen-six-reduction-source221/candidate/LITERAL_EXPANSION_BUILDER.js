function buildSixLiteralExpansion(core,zeroNine,nineMatched,syntax,parser) {
 const U=new Function(syntax+"\nreturn {eraseScopedLiteralLets,leanTypeAST};")(),defs={},raw={};
 const entries=[
  ["FifteenLow011SixEntry",["P","U","W","L","i"],core],
  ["MatchedNineLow011Entry",["P","U","W","L","i"],core],
  ["MatchedNineLow011HighExit",["P","U","W","L","i"],core],
  ["MatchedNineLow010TripleNine",["P","U","W","L","i"],core],
  ["FifteenSixSuccessorReduction",["P","U","W","L","i"],core],
  ["ZeroNineAlternatingFrame",["P","U","W","L","i"],zeroNine],
  ["ZeroNineAlternatingEdge",["P","W","i"],zeroNine],
  ["ZeroNineHighExit",["P","U","W","L","j"],zeroNine],
  ["ZeroNineFirstExit",["P","U","W","L","start"],zeroNine],
  ["Matched",["A","V","i","base"],nineMatched]
 ];
 for(const [name,args,text] of entries){
  raw[name]=parser.defbody(text,name);
  defs[name]={args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(raw[name]))};
 }
 let serial=0;
 function expand(n,env={},trail=[]){
  if(n.atom!==undefined)return env[n.atom]??n;
  if(n.op==="∀"||n.op==="∃"){
   const e={...env},bind=n.bind.map(old=>{const fresh="literalQ6_"+serial++;e[old]={atom:fresh};return fresh;});
   return {op:n.op,bind,body:expand(n.body,e,trail)};
  }
  if(n.op==="app"){
   const head=expand(n.head,env,trail),args=n.args.map(x=>expand(x,env,trail));
   if(head.atom&&defs[head.atom]){
    const key=head.atom,d=defs[key];
    if(args.length!==d.args.length||trail.includes(key))throw Error("expansion arity or cycle "+key);
    return expand(d.ast,Object.fromEntries(d.args.map((v,i)=>[v,args[i]])),[...trail,key]);
   }
   return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};
  }
  if(n.arg)return {op:n.op,arg:expand(n.arg,env,trail)};
  return {op:n.op,left:expand(n.left,env,trail),right:expand(n.right,env,trail)};
 }
 function print(n){
  if(n.atom!==undefined)return n.atom;
  if(n.op==="∀"||n.op==="∃")return "("+n.op+" "+n.bind.join(" ")+", "+print(n.body)+")";
  if(n.op==="app")return "("+print(n.head)+" "+n.args.map(print).join(" ")+")";
  if(n.arg)return "("+n.op+" "+print(n.arg)+")";
  return "("+print(n.left)+" "+n.op+(/[∧∨→]/.test(n.op)?"\n    ":" ")+print(n.right)+")";
 }
 function literal(s){return print(expand(U.leanTypeAST(U.eraseScopedLiteralLets(s))));}
 const expanded={};for(const [name,args] of entries)expanded[name]=literal(name+" "+args.join(" "));
 return {raw,expanded,literal};
}
return buildSixLiteralExpansion;