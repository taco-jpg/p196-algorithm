function sourceReviewUtilities(){
 function declarations(text){
  const marks=[...text.matchAll(/^(private )?(def|theorem)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];
  return marks.map((m,i)=>{let end=i+1<marks.length?marks[i+1].index:text.length;const print=text.indexOf("\n#print axioms",m.index);if(print>=0&&print<end)end=print;const whole=text.slice(m.index,end),assign=whole.indexOf(":=");if(assign<0)throw Error("Incomplete declaration "+m[3]);return{name:m[3],kind:m[2],private:!!m[1],whole,raw_type:whole.slice(m[0].length,assign),body:whole.slice(assign+2),offset:m.index};});
 }
 function header(text,name){const matches=[...text.matchAll(new RegExp("^(?:private )?(?:def|theorem)\\s+"+name+"\\b","gm"))];if(matches.length!==1)throw Error("Ambiguous public provider "+name);const m=matches[0],end=text.indexOf(":=",m.index+m[0].length);if(end<0)throw Error("Missing provider body");return text.slice(m.index+m[0].length,end);}
 function audit(text){const m=[...text.matchAll(/^example\b/gm)];return m.map((x,i)=>{const a=text.indexOf(":=",x.index+x[0].length),next=i+1<m.length?m[i+1].index:text.length,print=text.indexOf("\n#print axioms",a);return{raw_type:text.slice(x.index+x[0].length,a),body:text.slice(a+2,print>=0&&print<next?print:next)};});}
 function argumentsOf(raw){const names=[];let i=0;while(i<raw.length){while(i<raw.length&&/\s/.test(raw[i]))i++;if(raw[i]!=="(")break;const start=i++;let n=1;while(i<raw.length&&n){if(raw[i]==="(")n++;if(raw[i]===")")n--;i++;}if(n)throw Error("Unclosed caller binder");const b=raw.slice(start+1,i-1),colon=b.indexOf(":");if(colon<0)throw Error("Untyped caller binder");names.push(...b.slice(0,colon).trim().split(/\s+/));}return names;}
 function balanced(raw){const stack=[],left="([{",right=")]}";for(const c of raw){if(left.includes(c))stack.push(c);else if(right.includes(c)){if(stack.pop()!==left[right.indexOf(c)])return false;}}return stack.length===0;}
 return{declarations,header,audit,argumentsOf,balanced};
}

