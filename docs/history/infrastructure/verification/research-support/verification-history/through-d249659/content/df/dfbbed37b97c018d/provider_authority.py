"""Exact two-hunk source join followed by the literal original131 authority."""
from source_repair import verified_historical_source_view, load_literal

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 historical=verified_historical_source_view(C,W,exact,need)
 original=load_literal(W,'reference/provider131.original.py','original131_pending_authority',exact,need,C)
 original.verify_provider_authority(historical,P,W,R,L,K,exact,need,sha,pin)
