(function(){
  function parse(text){let i=0;function ws(){while(/\s/.test(text[i]||"")&&i<text.length)i++;}
    function value(){ws();let c=text[i];if(c==='"'){let s=i++;while(i<text.length){if(text[i]==="\\"){i+=2;continue;}if(text[i++]==='"')return JSON.parse(text.slice(s,i));}throw Error("string");}
      if(c==="["||c==="{"){i++;let a=c==="["?[]:{};ws();if(text[i]===(c==="["?"]":"}")){i++;return a;}for(;;){if(c==="["){a.push(value());}else{let key=value();ws();if(text[i++]!==":")throw Error("colon");a[key]=value();}ws();if(text[i]===","){i++;ws();if(text[i]===(c==="["?"]":"}")){i++;return a;}continue;}if(text[i++]===(c==="["?"]":"}"))return a;throw Error("close");}}
      for(const [w,v] of [["True",true],["False",false],["None",null]])if(text.slice(i,i+w.length)===w){i+=w.length;return v;}
      const n=text.slice(i).match(/^-?\d+(?:\.\d+)?/);if(n){i+=n[0].length;return Number(n[0]);}throw Error("literal at "+i+":"+text.slice(i,i+40));}
    let v=value();ws();if(i!==text.length)throw Error("tail "+text.slice(i));return v;}
  function py(v,level=0){const pad="    ".repeat(level),next="    ".repeat(level+1);if(v===null)return"None";if(v===true)return"True";if(v===false)return"False";if(typeof v==="string"||typeof v==="number")return JSON.stringify(v);if(Array.isArray(v))return v.length?"[\n"+v.map(x=>next+py(x,level+1)).join(",\n")+"\n"+pad+"]":"[]";const es=Object.entries(v);return es.length?"{\n"+es.map(([a,b])=>next+JSON.stringify(a)+": "+py(b,level+1)).join(",\n")+"\n"+pad+"}":"{}";}
  function assignments(text){let ms=[...text.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)],out={};for(let j=0;j<ms.length;j++){const m=ms[j],end=j+1<ms.length?ms[j+1].index:text.indexOf("\ndef ",m.index);const raw=text.slice(m.index+m[0].length,end).trim();try{out[m[1]]={start:m.index,end:m.index+m[0].length+raw.length,raw,value:parse(raw)};}catch(e){out[m[1]]={start:m.index,end:m.index+m[0].length+raw.length,raw,expression:true};}}return out;}
  return{parse,py,assignments};
})()