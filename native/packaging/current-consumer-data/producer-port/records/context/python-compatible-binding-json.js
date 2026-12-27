
function cmp(a,b){const x=Array.from(a),y=Array.from(b);for(let i=0;i<Math.min(x.length,y.length);i++){const d=x[i].codePointAt(0)-y[i].codePointAt(0);if(d)return d;}return x.length-y.length;}
function encode(value, options={}){
 const ascii=options.ascii!==false,sort=options.sort!==false,indent=options.indent===undefined?2:options.indent,newline=options.trailingNewline!==false;
 if(indent!==null&&indent!==2)throw Error("Only exact compact or two-space binding encodings supported");
 function quote(s){for(let i=0;i<s.length;i++){const c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const n=s.charCodeAt(++i);if(!(n>=0xdc00&&n<=0xdfff))throw Error("Unpaired surrogate in binding");}else if(c>=0xdc00&&c<=0xdfff)throw Error("Unpaired surrogate in binding");}let r=JSON.stringify(s);if(ascii)r=r.replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));return r;}
 function emit(v,level){if(v===null)return "null";if(typeof v==="string")return quote(v);if(typeof v==="boolean")return v?"true":"false";if(typeof v==="number"){if(!Number.isSafeInteger(v)||Object.is(v,-0))throw Error("Binding requires a safe exact integer");return String(v);}if(typeof v!=="object")throw Error("Unsupported binding value");const isArray=Array.isArray(v),keys=isArray?null:Object.keys(v);if(keys&&!sort&&keys.some(k=>/^(0|[1-9][0-9]*)$/.test(k)&&Number(k)<4294967295))throw Error("Unsorted binding requires no integer-index object keys");if(keys&&sort)keys.sort(cmp);const parts=isArray?v.map(x=>emit(x,level+1)):keys.map(k=>quote(k)+(indent===null?":":": ")+emit(v[k],level+1));if(!parts.length)return isArray?"[]":"{}";const a=isArray?"[":"{",b=isArray?"]":"}";return indent===null?a+parts.join(",")+b:a+"\n"+" ".repeat((level+1)*2)+parts.join(",\n"+" ".repeat((level+1)*2))+"\n"+" ".repeat(level*2)+b;}
 return emit(value,0)+(newline?"\n":"");
}
return {encode};
