
function expressionReviewer(lex) {
  const defs=new Map(); let nextId=1;
  const arities=new Map(); const expansions=[];
  const binary={"→":[10,"right"],"->":[10,"right"],"↔":[12,"right"],"∨":[20,"right"],"∧":[25,"right"],"=":[40,"left"],"≠":[40,"left"],"≤":[40,"left"],"<":[40,"left"],"≥":[40,"left"],">":[40,"left"],"+":[60,"left"],"-":[60,"left"],"*":[70,"left"],"/":[70,"left"],"%":[70,"left"]};
  function run(tokens,env=new Map()) {
    let i=0, scope=new Map(env);
    const atomStart=t=>t!==undefined&&(t==="("||t==="¬"||/^[\p{L}_0-9]/u.test(t))&&!["let","in","then","else"].includes(t);
    function app(fn,arg) {
      let head=fn, args=[arg];while(head[0]==="app"){args.unshift(head[2]);head=head[1];}
      if(head[0]==="id"&&defs.has(head[1])&&args.length===defs.get(head[1]).params.length) {
        const d=defs.get(head[1]), local=new Map(d.params.map((name,k)=>[name,args[k]]));
        for(const [name,rhs] of d.lets)local.set(name,run(rhs,local));
        expansions.push({name:head[1],arguments:args.length});
        return run(d.expr,local);
      }
      return ["app",fn,arg];
    }
    function atom(){
      const t=tokens[i++];
      if(t===undefined)throw Error("Unexpected expression EOF");
      if(t==="("){const v=expr(0);if(tokens[i++]!==")")throw Error("Missing expression close");return v;}
      if(t==="¬")return ["not",expr(75)];
      if(t==="let"){
        const name=tokens[i++];if(!/^[\p{L}_][\p{L}\p{N}_']*$/u.test(name)||tokens[i++]!==":=")throw Error("Unsupported let binder");
        const value=expr(0);if(tokens[i++]!==";")throw Error("Missing marked let boundary");
        const prior=scope;scope=new Map(scope);scope.set(name,value);const body=expr(0);scope=prior;return body;
      }
      if(t==="∀"||t==="∃"){
        const old=scope, local=new Map(scope), binds=[];
        while(tokens[i]!==","){
          if(tokens[i]===undefined)throw Error("Quantifier has no comma");
          if(tokens[i]==="("||tokens[i]==="{"){
            const open=tokens[i++],close=open==="("?")":"}", names=[];
            while(tokens[i]!==":"&&tokens[i]!==close){if(tokens[i]===undefined)throw Error("Bad quantified binder");names.push(tokens[i++]);}
            let ty=null;
            if(tokens[i]===":"){i++;const start=i;let depth=0;while(!(depth===0&&tokens[i]===close)){if(tokens[i]===undefined)throw Error("Bad quantified type");if(tokens[i]==="(")depth++;if(tokens[i]===")")depth--;i++;}ty=run(tokens.slice(start,i),local);}
            if(tokens[i++]!==close)throw Error("Bad quantified close");
            for(const name of names){const id=nextId++;binds.push([id,ty]);local.set(name,["bound",id]);}
          } else {
            const name=tokens[i++];if(!/^[\p{L}_][\p{L}\p{N}_'.]*$/u.test(name))throw Error("Bad quantified name:"+name);
            const id=nextId++;binds.push([id,null]);local.set(name,["bound",id]);
          }
        }
        i++;scope=local;let body=expr(0);scope=old;
        for(const [id,ty]of binds.reverse())body=[t==="∀"?"forall":"exists",id,ty,body];
        return body;
      }
      if(t==="False"||t==="True")return["id",t];
      if(/^[0-9]+$/.test(t))return["num",t];
      if(/^[\p{L}_][\p{L}\p{N}_'.]*$/u.test(t))return scope.has(t)?scope.get(t):["id",t];
      throw Error("Unsupported expression token:"+t);
    }
    function expr(min) {
      let lhs=atom();
      for(;;){
        const t=tokens[i],op=binary[t];
        if(op&&op[0]>=min){i++;const rhs=expr(op[0]+(op[1]==="left"?1:0));lhs=[t==="->"?"→":t,lhs,rhs];continue;}
        if(atomStart(t)&&90>=min){lhs=app(lhs,atom());continue;}
        break;
      }return lhs;
    }
    const result=expr(0);if(i!==tokens.length)throw Error("Unconsumed expression at "+i+": "+tokens.slice(i,i+12).join(" "));
    return result;
  }
  function addDefinition(raw,name,params) {
    const eq=raw.indexOf(":=");if(eq<0)throw Error("No definition body:"+name);
    let body=raw.slice(eq+2).trim(),lets=[];
    for(;;){const m=/^let\s+([\p{L}_][\p{L}\p{N}_']*)\s*:=\s*([^\n]+)\n/u.exec(body);if(!m)break;lets.push([m[1],lex(m[2])]);body=body.slice(m[0].length).trimStart();}
    defs.set(name,{params,lets,expr:lex(body)});arities.set(name,params.length);
  }
  function canon(node,stack=[]) {
    if(node===null)return null;
    if(node[0]==="forall"||node[0]==="exists"){return[node[0],canon(node[2],stack),canon(node[3],stack.concat(node[1]))];}
    if(node[0]==="bound"){const pos=stack.lastIndexOf(node[1]);if(pos<0)throw Error("Unbound alpha variable:"+node[1]);return["bound",stack.length-1-pos];}
    return node.map((x,k)=>k===0?x:Array.isArray(x)?canon(x,stack):x);
  }
  function rawCanon(node,scope=[]){return canon(node,scope);}
  function binderGroups(args) {
    const out=[];let i=0;while(i<args.length){const open=args[i++],close={"(":")","{":"}","[":"]"}[open];if(!close)throw Error("Bad telescope opening");
      const inner=[];let depth=1;while(depth){const t=args[i++];if(t===undefined)throw Error("Unclosed telescope");if(t===open)depth++;if(t===close)depth--;if(depth)inner.push(t);}
      const colon=inner.indexOf(":");if(colon<1)throw Error("No telescope colon");
      out.push({names:inner.slice(0,colon),type:inner.slice(colon+1),kind:open});
    }return out;
  }
  function fullType(args,type) {
    const env=new Map(),binds=[],groups=binderGroups(args);
    for(const group of groups){const ty=run(group.type,env);for(const n of group.names){const id=nextId++;env.set(n,["bound",id]);binds.push({name:n,id,type:ty,kind:group.kind});}}
    const result=run(type,env);let node=result;for(const b of [...binds].reverse())node=["forall",b.id,b.type,node];
    return{node,canon:canon(node),env,binds,result};
  }
  return{run,addDefinition,canon,rawCanon,binderGroups,fullType,defs,arities,expansions};
}
