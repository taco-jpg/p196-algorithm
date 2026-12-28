function runSavedReview(checkerRaw,inputRaw){return new Function(checkerRaw+"return reviewSelectedSeedLiteral;")()(JSON.parse(inputRaw));}
