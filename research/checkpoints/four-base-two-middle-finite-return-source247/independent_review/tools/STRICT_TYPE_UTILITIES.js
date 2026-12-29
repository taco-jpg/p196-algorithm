
function makeStrictReview(U, definitionDecls) {
  const templates={};
  for (const d of definitionDecls) {
    const p=U.telescope(d.header);
    if(templates[d.name])throw Error("Duplicate definition "+d.name);
    templates[d.name]={args:p.args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(d.body)),raw:d};
  }
  function canonical(ast,env={},depth=0){
    if(ast.atom!==undefined)return {atom:env[ast.atom]??ast.atom};
    if(ast.op==="∀"||ast.op==="∃"){
      if(ast.bind.some(x=>!/^[A-Za-z_$][A-Za-z0-9_$']*$/.test(x)))throw Error("Typed binder unsupported");
      const next={...env},bind=ast.bind.map((x,i)=>{const y="$"+depth+"_"+i;next[x]=y;return y;});
      return {op:ast.op,bind,body:canonical(ast.body,next,depth+1)};
    }
    if(ast.op==="app"){
      const head=canonical(ast.head,env,depth),args=ast.args.map(x=>canonical(x,env,depth));
      return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};
    }
    if(ast.arg)return {op:ast.op,arg:canonical(ast.arg,env,depth)};
    return {op:ast.op,left:canonical(ast.left,env,depth),right:canonical(ast.right,env,depth)};
  }
  function expanded(text){
    let serial=0,expansions=[];
    function visit(node,env={},stack=[]){
      if(node.atom!==undefined)return env[node.atom]??{atom:node.atom};
      if(node.op==="∀"||node.op==="∃"){
        if(node.bind.some(x=>!/^[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("Unsupported binder");
        const inner={...env},bind=node.bind.map(x=>{const y="$h"+(serial++);inner[x]={atom:y};return y;});
        return {op:node.op,bind,body:visit(node.body,inner,stack)};
      }
      if(node.op==="app"){
        let head=visit(node.head,env,stack),args=node.args.map(x=>visit(x,env,stack));
        if(head.op==="app"){args=[...head.args,...args];head=head.head;}
        const key=head.atom,def=templates[key];
        if(def){
          if(stack.includes(key))throw Error("Recursive proposition "+key);
          if(args.length!==def.args.length)throw Error("Definition arity "+key);
          const subst=Object.fromEntries(def.args.map((x,i)=>[x,args[i]]));
          expansions.push(key);
          return visit(def.ast,subst,[...stack,key]);
        }
        return {op:"app",head,args};
      }
      if(node.arg)return {op:node.op,arg:visit(node.arg,env,stack)};
      return {op:node.op,left:visit(node.left,env,stack),right:visit(node.right,env,stack)};
    }
    const ast=visit(U.leanTypeAST(U.eraseScopedLiteralLets(text)));
    return {ast:canonical(ast),expansions};
  }
  function compare(source,literal){
    const a=expanded(source),b=expanded(literal);
    return {pass:JSON.stringify(a.ast)===JSON.stringify(b.ast),
      source_ast:a.ast,literal_ast:b.ast,
      source_expansions:a.expansions,literal_expansions:b.expansions};
  }
  function binders(header){
    const t=U.telescope(header);
    return {args:t.args,result:t.result,groups:t.groups.map(group=>{
      const s=group.slice(1,-1),i=s.indexOf(":");
      return {delimiter:group[0],names:s.slice(0,i).trim().split(/\s+/),type:s.slice(i+1).trim()};
    })};
  }
  return {templates,canonical,expanded,compare,binders};
}

