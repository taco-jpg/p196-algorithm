function makeByteTransport(H) {
  function utf8Text(b) {
    if (!(b instanceof Uint8Array)) throw Error("Uint8Array required");
    const parts=[],units=[]; function put(c){units.push(c);if(units.length>=8192){parts.push(String.fromCharCode(...units));units.length=0;}}
    for(let i=0;i<b.length;){
      const x=b[i++]; let cp, n;
      if(x<128){put(x);continue;}
      if(x>=194&&x<=223){cp=x&31;n=1;}
      else if(x>=224&&x<=239){cp=x&15;n=2;}
      else if(x>=240&&x<=244){cp=x&7;n=3;}
      else throw Error("Invalid UTF8 lead");
      if(i+n>b.length)throw Error("Truncated UTF8");
      for(let k=0;k<n;k++){const y=b[i++];if((y&192)!==128)throw Error("Invalid UTF8 continuation");cp=(cp<<6)|(y&63);}
      if((n===1&&cp<128)||(n===2&&cp<2048)||(n===3&&cp<65536)||cp>1114111||(cp>=55296&&cp<=57343))throw Error("Noncanonical UTF8");
      if(cp<65536)put(cp);else{cp-=65536;put(55296+(cp>>>10));put(56320+(cp&1023));}
    }
    if(units.length)parts.push(String.fromCharCode(...units));
    return parts.join("");
  }
  function base64(b) {
    const t="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",parts=[];let out="";
    for(let i=0;i<b.length;i+=3){const a=b[i],haveB=i+1<b.length,haveC=i+2<b.length,c=haveB?b[i+1]:0,d=haveC?b[i+2]:0;
      out+=t[a>>>2]+t[((a&3)<<4)|(c>>>4)]+(haveB?t[((c&15)<<2)|(d>>>6)]:"=")+(haveC?t[d&63]:"=");
      if(out.length>=16384){parts.push(out);out="";}
    }
    if(out)parts.push(out);return parts.join("");
  }
  return {utf8Text,base64};
}
return makeByteTransport;