function buildPositiveSixLiteral(newWrapper,oldWrapper,future,syntax) {
 const U=new Function(syntax+"\nreturn {decls,eraseScopedLiteralLets,leanTypeAST};")(),defs={},raw={};
 const entries=[["FifteenSixPositiveFutureFilter",["U","L","i"],newWrapper],["FifteenSixFutureFilter",["U","L","i"],oldWrapper],["SixElevenFutureSuccessorPorts",["q","L","i"],future]];
 for(const [name,args,text]of entries){raw[name]=U.decls(text).find(x=>x.name===name).body.trim();defs[name]={args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(raw[name]))};}
 let serial=0;
 function expand(n,env={},trail=[]){
  if(n.atom!==undefined)return env[n.atom]??n;
  if(n.op==="∀"||n.op==="∃"){const e={...env},bind=n.bind.map(x=>{const name="literalPositiveSix_"+serial++;e[x]={atom:name};return name;});return {op:n.op,bind,body:expand(n.body,e,trail)};}
  if(n.op==="app"){const head=expand(n.head,env,trail),args=n.args.map(x=>expand(x,env,trail));if(head.atom&&defs[head.atom]){const d=defs[head.atom];if(args.length!==d.args.length||trail.includes(head.atom))throw Error("Bad expansion "+head.atom);return expand(d.ast,Object.fromEntries(d.args.map((x,i)=>[x,args[i]])),[...trail,head.atom]);}return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};}
  if(n.arg)return {op:n.op,arg:expand(n.arg,env,trail)};
  return {op:n.op,left:expand(n.left,env,trail),right:expand(n.right,env,trail)};
 }
 function print(n){if(n.atom!==undefined)return n.atom;if(n.op==="∀"||n.op==="∃")return "("+n.op+" "+n.bind.join(" ")+", "+print(n.body)+")";if(n.op==="app")return "("+print(n.head)+" "+n.args.map(print).join(" ")+")";if(n.arg)return "("+n.op+" "+print(n.arg)+")";return "("+print(n.left)+" "+n.op+(/[∧∨→]/.test(n.op)?"\n    ":" ")+print(n.right)+")";}
 const literal=s=>print(expand(U.leanTypeAST(U.eraseScopedLiteralLets(s))));
 return {raw,expanded:Object.fromEntries(entries.map(([name,args])=>[name,literal(name+" "+args.join(" "))])),literal};
}
return buildPositiveSixLiteral;
