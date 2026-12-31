function makeTypeReader(){
 const prec={"∈":50,"↔":20,"→":25,"∨":30,"∧":35,"=":50,"≠":50,"≤":50,"<":50,"≥":50,">":50,"+":65,"-":65,"*":70,"/":70,"%":70};
 const right=new Set(["↔","→","∨","∧"]);
 function strip(s){let o="",i=0,d=0;while(i<s.length){if(s.slice(i,i+2)==="/-"){d++;i+=2;continue;}if(d&&s.slice(i,i+2)==="-/"){d--;i+=2;continue;}if(d){o+=s[i]==="\n"?"\n":" ";i++;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){o+=" ";i++;}continue;}o+=s[i++];}if(d)throw Error("comment");return o;}
 function tokenize(s){let out=[],pos=0;const r=/\s+|:=|[A-Za-z_][A-Za-z0-9_'.]*|\d+|[(){}[\],;:∀∃↔→∨∧¬∈=≠≤<≥>+\-*\/%]/gy;while(pos<s.length){r.lastIndex=pos;let m=r.exec(s);if(!m)throw Error("token "+s.slice(pos,pos+40));pos=r.lastIndex;if(!/^\s+$/.test(m[0]))out.push(m[0]);}return out;}
 function parse(text){
  let s=strip(text).trim(),lets=[];while(s.startsWith("let ")){let m=s.match(/^let\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([^\n]+)\n/);if(!m)throw Error("let");lets.push([m[1],parse(m[2])]);s=s.slice(m[0].length).trimStart();}
  let ts=tokenize(s),p=0;const peek=()=>ts[p],take=x=>{if(ts[p++]!==x)throw Error("expected "+x+" "+p);};
  function starts(t){return t==="("||t==="∀"||t==="∃"||/^[A-Za-z_0-9]/.test(t||"");}
  function atom(){let t=ts[p++];if(t==="¬")return["not",expr(80)];if(t==="("){let a=expr(0);take(")");return a;}if(t==="∀"||t==="∃"){let ns=[];while(peek()!==","&&peek()!==":"){if(!/^[A-Za-z_]/.test(peek()||""))throw Error("binder");ns.push(ts[p++]);}let ty=null;if(peek()===":"){p++;ty=expr(0);}take(",");let b=expr(0);for(let k=ns.length-1;k>=0;k--)b=["bind",t,ns[k],ty,b];return b;}if(/^\d+$/.test(t||""))return["num",t];if(/^[A-Za-z_][A-Za-z0-9_'.]*$/.test(t||""))return["id",t];throw Error("atom "+t);}
  function expr(min){let a=atom();while(p<ts.length){let op=peek();if(starts(op)&&90>=min){a=["app",a,expr(91)];continue;}let bp=prec[op];if(bp===undefined||bp<min)break;p++;a=["op",op,a,expr(bp+(right.has(op)?0:1))];}return a;}
  let a=expr(0);if(p!==ts.length)throw Error("unconsumed "+ts.slice(p,p+8));for(let k=lets.length-1;k>=0;k--)a=["let",lets[k][0],lets[k][1],a];return a;
 }
 function declaration(text,name){
  let c=strip(text),m=new RegExp("^(?:private )?(theorem|def)\\s+"+name+"\\b","m").exec(c);if(!m)throw Error("missing "+name);
  let p=m.index+m[0].length,groups=[];const ws=()=>{while(/\s/.test(c[p]||""))p++;};ws();
  while(c[p]==="("){let begin=++p,d=1;while(d&&p<c.length){if(c[p]==="(")d++;if(c[p]===")")d--;p++;}if(d)throw Error("group");let g=c.slice(begin,p-1),q=0,depth=0;for(;q<g.length;q++){if(g[q]==="(")depth++;if(g[q]===")")depth--;if(g[q]===":"&&!depth)break;}if(q===g.length)throw Error("type");let ty=g.slice(q+1).trim();for(let n of g.slice(0,q).trim().split(/\s+/))groups.push({name:n,type:ty,ast:parse(ty)});ws();}
  if(c[p++]!==":")throw Error("result");let begin=p,d=0;while(p<c.length){if(c[p]==="(")d++;if(c[p]===")")d--;if(!d&&c.slice(p,p+2)===":="&&!/\blet\s+\w+\s*$/.test(c.slice(begin,p)))break;p++;}if(p===c.length)throw Error("body");let result=c.slice(begin,p).trim(),rest=c.slice(p+2),next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);
  return{name,kind:m[1],groups,result,resultAst:parse(result),body:rest.slice(0,next?next.index:rest.length).trim(),header:c.slice(m.index,p)};
 }
 function normalizer(defs){
  let fresh=0;
  function norm(a,env=new Map()){let k=a[0];if(k==="id")return env.has(a[1])?env.get(a[1]):defs[a[1]]&&defs[a[1]].params.length===0?norm(defs[a[1]].ast,env):["free",a[1]];if(k==="not")return["not",norm(a[1],env)];if(k==="num")return a;if(k==="let"){let e=new Map(env);e.set(a[1],norm(a[2],env));return norm(a[3],e);}if(k==="bind"){let id=fresh++,ty=a[3]===null?null:norm(a[3],env),e=new Map(env);e.set(a[2],["bound",id]);return["bind",a[1],id,ty,norm(a[4],e)];}if(k==="op")return["op",a[1],norm(a[2],env),norm(a[3],env)];if(k==="app"){let args=[],h=a;while(h[0]==="app"){args.unshift(h[2]);h=h[1];}let f=norm(h,env);args=args.map(x=>norm(x,env));if(f[0]==="free"&&defs[f[1]]){let d=defs[f[1]],e=new Map();if(args.length<d.params.length)throw Error("partial "+f[1]);d.params.forEach((n,i)=>e.set(n,args[i]));f=norm(d.ast,e);args=args.slice(d.params.length);}return args.reduce((x,y)=>["app",x,y],f);}throw Error("AST "+k);}
  function canon(a,stack=[]){if(a[0]==="bound"){let p=stack.lastIndexOf(a[1]);if(p<0)throw Error("escaped bound");return["bound",stack.length-1-p];}if(a[0]==="bind")return["bind",a[1],a[3]===null?null:canon(a[3],stack),canon(a[4],[...stack,a[2]])];return a.map(x=>Array.isArray(x)?canon(x,stack):x);}
  return a=>canon(norm(a));
 }
 function defFrom(text,name){let d=declaration(text,name);if(d.kind!=="def")throw Error("not def");return{params:d.groups.map(g=>g.name),ast:parse(d.body),raw:d};}
 return{strip,parse,declaration,normalizer,defFrom};
}
function expandListLiterals(text) {
 function scan(s) {
  let out="";
  for(let i=0;i<s.length;i++){
   if(s[i]!=="["){out+=s[i];continue;}
   let depth=1,j=i+1;
   for(;j<s.length&&depth;j++){if(s[j]==="[")depth++;if(s[j]==="]")depth--;}
   if(depth)throw Error("Unclosed list literal");
   const inner=s.slice(i+1,j-1),parts=[];let level=0,start=0;
   for(let k=0;k<inner.length;k++){
    if("([".includes(inner[k]))level++;
    if(")]".includes(inner[k]))level--;
    if(inner[k]===","&&level===0){parts.push(inner.slice(start,k).trim());start=k+1;}
   }
   if(inner.trim())parts.push(inner.slice(start).trim());
   if(parts.some(p=>!p))throw Error("Empty list element");
   let term="List.nil";
   for(let k=parts.length-1;k>=0;k--)term="(List.cons ("+scan(parts[k])+") "+term+")";
   out+=term;i=j-1;
  }
  return out;
 }
 return scan(text);
}

function scheduledTypeSyntax(s){
 s=s.replace(/\(prefixFrontier\s+([A-Za-z_]\w*)\s+([A-Za-z_]\w*)\)\.flatMap\s+(?:SevenColumn\.)?overflowPred/g,"List.flatMap SevenColumn.overflowPred (prefixFrontier $1 $2)");
 s=s.replace(/\b([A-Za-z_]\w*)\.getD\b/g,"List.getD $1");
 s=s.replace(/\b([A-Za-z_]\w*)\.length\b/g,"(List.length $1)");
 s=s.replace(/(?<![A-Za-z0-9_.])overflowPred\b/g,"SevenColumn.overflowPred");
 return expandListLiterals(s);
}
function scheduledNatAnnotations(a){
 if(!Array.isArray(a))return a;
 if(a[0]==="bind"){
  let ty=a[3];
  if(ty===null){if(!/^(?:i|j|k|m|b|s|_literal[0-9]+)$/.test(a[2]))throw Error("untyped binder "+a[2]);ty=["id","Nat"];}
  return["bind",a[1],a[2],scheduledNatAnnotations(ty),scheduledNatAnnotations(a[4])];
 }
 return a.map(x=>Array.isArray(x)?scheduledNatAnnotations(x):x);
}

function incomingSyntax(s){s=scheduledTypeSyntax(s);s=s.replace(/([∀∃])((?:\s*\([^()]+\))+)\s*,/g,(_,q,groups)=>[...groups.matchAll(/\(([^()]+)\)/g)].map(m=>q+" "+m[1]+", ").join(""));s=s.replace(/\bDirect196Nongrowth\.GlobalFrontier\.NongrowthRun\b/g,"NongrowthRun").replace(/\bDirect196Nongrowth\.FullProfiledFrontier\.FullProfiledRun\b/g,"FullProfiledRun").replace(/\bDecimalDigits\.carry\b/g,"carry");return s;}

function normalizeDefinitionalNot(a){if(!Array.isArray(a))return a;if(a[0]==="not")return ["op","→",normalizeDefinitionalNot(a[1]),["free","False"]];return a.map(x=>Array.isArray(x)?normalizeDefinitionalNot(x):x);}
