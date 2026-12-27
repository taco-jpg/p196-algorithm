function(){
 function balanced(s){const stack=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of s){if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])return false;}}return stack.length===0;}
 function top(s,token){let st=[];for(let i=0;i<s.length;i++){const c=s[i];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c))st.pop();else if(st.length===0&&s.startsWith(token,i))return i;}return -1;}
 function strip(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")&&balanced(s.slice(1,-1)))s=s.slice(1,-1).trim();return s;}
 function split(s,token){s=strip(s);const i=top(s,token);return i<0?null:[s.slice(0,i).trim(),s.slice(i+token.length).trim()];}
 function fields(s){s=strip(s);if(s.startsWith("∃"))return [s];const q=split(s,"∧");return q?[q[0],...fields(q[1])]:[strip(s)];}
 function project(s,path){for(const p of path){const q=split(s,"∧");if(!q)throw Error("Non-conjunction projection "+p+" in "+s);s=q[p-1];}return strip(s);}
 function apply(s,count){for(let i=0;i<count;i++){const q=split(s,"→");if(!q)throw Error("No arrow in "+s);s=q[1];}return strip(s);}
 function decl(t,name){const m=new RegExp("^(?:(?:private|protected) )?(theorem|lemma|def|abbrev) "+name+"\\b","m").exec(t);if(!m)throw Error("Missing "+name);const z=t.indexOf("\n\n",m.index),full=t.slice(m.index,z<0?t.length:z);const cut=full.indexOf(":=");return {name,kind:m[1],full,header:cut<0?full:full.slice(0,cut).trim()};}
 function result(d){const s=d.header.slice(d.header.indexOf(d.name)+d.name.length);const i=top(s,":");if(i<0)throw Error("No result "+d.name);return s.slice(i+1).trim();}
 function parameters(d){const s=d.header.slice(d.header.indexOf(d.name)+d.name.length);const i=top(s,":");return s.slice(0,i).trim();}
 function rhs(d){const i=d.full.indexOf(":=");if(i<0)throw Error("No RHS "+d.name);return d.full.slice(i+2).trim();}
 function ex(s){s=strip(s);if(!s.startsWith("∃"))throw Error("No existential");const i=top(s,",");return {binders:s.slice(1,i).trim(),fields:fields(s.slice(i+1))};}
 return {balanced,top,strip,split,fields,project,apply,decl,result,parameters,rhs,ex};
}
