  function lex(text){
    const out=[];let at=0,line=0;
    const pattern=/^(?::=|→|≤|≥|≠|∧|∨|∀|∃|¬|[()=:,<+*/%>-]|[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/;
    while(at<text.length){
      if(/\s/.test(text[at])){if(text[at]==="\n")line++;at++;continue;}
      const m=text.slice(at).match(pattern);if(!m)throw Error("unsupported contract token "+text.slice(at,at+30));
      out.push({v:m[0],line});at+=m[0].length;
    }return out;
  }
  const priorities={"→":25,"∨":30,"∧":35,"=":50,"≠":50,"<":50,"≤":50,">":50,"≥":50,"+":65,"-":65,"*":70,"/":70,"%":70};
  class Parser {
    constructor(tokens){this.t=tokens;this.i=0;}
    peek(){return this.t[this.i]?.v;}
    take(v){const x=this.t[this.i++];if(v!==undefined&&x?.v!==v)throw Error("contract parse expected "+v+" got "+x?.v);return x;}
    starts(){const v=this.peek();return v==="("||v==="let"||/^[A-Za-z_0-9]/.test(v||"");}
    atom(){
      const v=this.peek();
      if(v==="¬"){this.take();return {k:"not",body:this.expr(40)};}
      if(v==="("){this.take();const a=this.expr(0);this.take(")");return a;}
      if(v==="∀"||v==="∃"){this.take();const names=[];while(this.peek()!==","){const x=this.take().v;if(!/^[A-Za-z_]/.test(x))throw Error("untyped binder only");names.push(x);}this.take(",");return {k:"quant",q:v,names,body:this.expr(0)};}
      if(v==="let"){this.take();const name=this.take().v;this.take(":=");const line=this.t[this.i]?.line;const begin=this.i;while(this.i<this.t.length&&this.t[this.i].line===line)this.i++;const p=new Parser(this.t.slice(begin,this.i));const value=p.expr(0);if(p.i!==p.t.length)throw Error("let line residual");return {k:"let",name,value,body:this.expr(0)};}
      if(!/^[A-Za-z_0-9]/.test(v||""))throw Error("invalid atom "+v);return {k:"atom",v:this.take().v};
    }
    expr(min){let left=this.atom();while(this.i<this.t.length){if(this.starts()&&90>=min){const arg=this.atom();left={k:"app",f:left,arg};continue;}const op=this.peek(),p=priorities[op];if(p===undefined||p<min)break;this.take();const right=this.expr(p+(["→","∨","∧"].includes(op)?0:1));left={k:"op",op,left,right};}return left;}
  }
  function parse(text){const p=new Parser(lex(text));const a=p.expr(0);if(p.i!==p.t.length)throw Error("residual contract "+p.peek());return a;}
  function block(source,name,kind){
    const re=new RegExp("^(?:private )?"+kind+" "+name+"\\b","m");const m=re.exec(source);if(!m)throw Error("missing "+kind+" "+name);
    const tail=source.slice(m.index);const next=/\n(?:(?:private )?(?:theorem|def) |#check |#print |end )/.exec(tail);return tail.slice(0,next?next.index:undefined).trim();
  }
  function signature(source,name,kind){
    const text=block(source,name,kind);const nameEnd=text.indexOf(name)+name.length;let p=nameEnd;const groups=[];
    while(true){while(/\s/.test(text[p]||""))p++;if(text[p]!=="(")break;const begin=++p;let depth=1;while(depth){if(text[p]==="(")depth++;if(text[p]===")")depth--;p++;if(p>text.length)throw Error("unterminated binder");}const group=text.slice(begin,p-1);let d=0,colon=-1;for(let j=0;j<group.length;j++){if(group[j]==="(")d++;if(group[j]===")")d--;if(group[j]===":"&&d===0){colon=j;break;}}if(colon<0)throw Error("typed header binder");const names=group.slice(0,colon).trim().split(/\s+/);groups.push({names,type:group.slice(colon+1).trim()});}
    while(/\s/.test(text[p]||""))p++;if(text[p++]!==":")throw Error("result colon");const start=p;let depth=0;for(;p<text.length-1;p++){if(text[p]==="(")depth++;if(text[p]===")")depth--;if(depth===0&&text.slice(p,p+2)===":="&&(kind==="def"||/^\s*by\b/.test(text.slice(p+2))||/^[ \t]*\r?\n/.test(text.slice(p+2))))break;}if(p>=text.length-1)throw Error("proof separator");
    return {name,groups,result:text.slice(start,p).trim(),body:text.slice(p+2).trim(),full:text};
  }

const defs={};
  function normalizedNode(root){
    let fresh=0;
    function go(node,env){
      if(node.k==="not")return {k:"not",body:go(node.body,env)};
      if(node.k==="atom")return env[node.v]||node;
      if(node.k==="bound")return node;
      if(node.k==="let"){const value=go(node.value,env);return go(node.body,{...env,[node.name]:value});}
      if(node.k==="quant"){const next={...env};const ids=node.names.map(n=>{const id=fresh++;next[n]={k:"bound",id};return id;});return {k:"quant",q:node.q,ids,body:go(node.body,next)};}
      if(node.k==="op")return {k:"op",op:node.op,left:go(node.left,env),right:go(node.right,env)};
      if(node.k==="app"){const args=[];let f=node;while(f.k==="app"){args.unshift(f.arg);f=f.f;}const def=f.k==="atom"?defs[f.v]:undefined;if(def){if(args.length!==def.params.length)throw Error("partial predicate application "+f.v);const actual=args.map(a=>go(a,env));const denv={};def.params.forEach((p,i)=>denv[p]=actual[i]);return go(def.body,denv);}return {k:"app",f:go(node.f,env),arg:go(node.arg,env)};}
      throw Error("unknown node");
    }
    return go(root,{});
  }

return {parse,signature,block,normalizedNode,normalized:text=>normalizedNode(parse(text)),
 define:(name,source)=>{const sig=signature(source,name,"def");if(sig.result!=="Prop")throw Error("nonProp definition");defs[name]={params:sig.groups.flatMap(x=>x.names),body:parse(sig.body)};return sig;},
 declarationNames:text=>[...text.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1]}))
};
