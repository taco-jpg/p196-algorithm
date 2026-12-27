function(text){
 let i=0;const kinds={};const ws=()=>{while(i<text.length&&/\s/.test(text[i]))i++};
 const string=()=>{const start=i++;while(i<text.length){if(text[i]==="\\"){i+=2;continue;}if(text[i++]==='"')return JSON.parse(text.slice(start,i));}throw Error("JSON string");};
 const value=path=>{ws();const ch=text[i];if(ch==="{"){i++;ws();if(text[i]==="}"){i++;return;}while(true){ws();if(text[i]!=='"')throw Error("JSON key");const key=string();ws();if(text[i++]!==":")throw Error("JSON colon");value([...path,key]);ws();const q=text[i++];if(q==="}")return;if(q!==",")throw Error("JSON object separator");}}
 else if(ch==="["){i++;ws();if(text[i]==="]"){i++;return;}let n=0;while(true){value([...path,n++]);ws();const q=text[i++];if(q==="]")return;if(q!==",")throw Error("JSON array separator");}}
 else if(ch==='"'){string();}
 else if(ch==="t"&&text.slice(i,i+4)==="true")i+=4;
 else if(ch==="f"&&text.slice(i,i+5)==="false")i+=5;
 else if(ch==="n"&&text.slice(i,i+4)==="null")i+=4;
 else {const m=text.slice(i).match(/^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/);if(!m)throw Error("JSON value");i+=m[0].length;kinds[JSON.stringify(path)]=/[.eE]/.test(m[0])?"float":"int";}};
 value([]);ws();if(i!==text.length)throw Error("JSON trailing bytes");return kinds;
}
