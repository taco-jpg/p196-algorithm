(function ReproduceFifthAppend02(input,texts){
 const load=key=>{if(key!=="RootRecoveryUtilitiesSource")throw Error("Unexpected integrity-helper key");return texts[input.integrity_H.git_blob];};
 const H=eval(texts[input.integrity_H.git_blob]);const G=eval(texts[input.integrity_G.git_blob]);const P=eval(texts[input.constant_parser.git_blob]);
 const verifier=eval(texts[input.verifier.git_blob]);const derive=eval(texts[input.pins.generator.git_blob]);
 return verifier(input,texts,H,G,P,derive);
})
