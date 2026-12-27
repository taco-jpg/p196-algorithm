function readPythonConstants(text) {
 const env={},spans={}; let p=0;
 function ws(){while(/\s/.test(text[p]??"")&&p<text.length)p++;}
 function val(){ws();const start=p,c=text[p];let v;
  if(c==='"'||c==="'"){const q=c;p++;let raw="";while(p<text.length&&text[p]!==q){if(text[p]==="\\"){raw+=text[p++];if(p<text.length)raw+=text[p++];}else raw+=text[p++];}if(text[p++]!==q)throw Error("Unclosed string");v=q==='"'?JSON.parse('"'+raw+'"'):raw.replace(/\\'/g,"'").replace(/\\\\/g,"\\");}
  else if(c==="["||c==="("){p++;v=[];ws();while(text[p]!== (c==="["?"]":")")){v.push(val());ws();if(text[p]===","){p++;ws();}else break;}if(text[p++]!==(c==="["?"]":")"))throw Error("Unclosed list");}
  else if(c==="{"){p++;ws();v={};let set=null;while(text[p]!=="}"){const k=val();ws();if(text[p]===":"){p++;v[k]=val();}else{if(!set)set=[];set.push(k);}ws();if(text[p]===","){p++;ws();}else break;}if(text[p++]!=="}")throw Error("Unclosed dict");if(set)v=set;}
  else if(/[0-9-]/.test(c)){const m=/^-?\d+/.exec(text.slice(p));if(!m)throw Error("Bad integer");p+=m[0].length;v=Number(m[0]);}
  else {const m=/^[A-Za-z_][A-Za-z_0-9]*/.exec(text.slice(p));if(!m)throw Error("Bad literal at "+p);p+=m[0].length;const k=m[0];if(k==="True")v=true;else if(k==="False")v=false;else if(k==="None")v=null;else if(Object.hasOwn(env,k))v=env[k];else throw Error("Unknown constant "+k);}
  const end=p;ws();if(text[p]==="+"){p++;v=v+val();}else p=end;return v;
 }
 const re=/^([A-Z_0-9]+) = /gm;let m;
 while((m=re.exec(text))){p=m.index+m[0].length;env[m[1]]=val();spans[m[1]]={start:m.index,end:p,text:text.slice(m.index,p)};re.lastIndex=p;}
 return {values:env,spans};
}
