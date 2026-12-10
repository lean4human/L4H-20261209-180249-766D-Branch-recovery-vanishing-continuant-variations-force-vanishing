# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Branch recovery: vanishing continuant variations force vanishing parameter variations

## Original statement

    Define continuants over $\mathbb R[x]$ by $P_0=1$, $P_1=x$, $P_{k+2}=xP_{k+1}-q_kP_k$. For real parameter variations $\dot q_k$ define $\dot P_0=\dot P_1=0$ and $\dot P_{k+2}=x\dot P_{k+1}-\dot q_kP_k-q_k\dot P_k$ (the derivative of the recurrence). Let $m\ge0$. If $q_0,\dots,q_{m-1}\ne0$ and $\dot P_m=\dot P_{m+1}=0$ as polynomials, then $\dot q_k=0$ for every $0\le k\le m-1$.

## Source or original work

    Mathesis: koljancic-oblak-2026-question-5-11-even-loop-path, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23920567-koljancic-oblak-question-5-11-arxiv-2604-21552v1-section-5-nssp-witnesses/blob/43b6d09aa12cd6e19811ae72b86bb58b207beb33/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 4902..5012 sha256 310d9ca2453aa1e161093c899272f727863540bdc8eded752a9e59bb9a1e16f0; quote_2: bytes 4186..4236 sha256 98643efb863c6259a0d42b0111a894d2aff434b1caf5d4105f5a63770b39fd60; quote_3: bytes 4588..4640 sha256 5173e93be9afdf65a9cae04cd74542a48411fcbaedf0a1e40454d66450e5ca4a
    Mathesis target: mathesis-papers/10.5281-zenodo.23920567-koljancic-oblak-question-5-11-arxiv-2604-21552v1-section-5-nssp-witnesses/direct-4d98853e0124260b73ed98ae
    Source SHA-256: 3484674e1d7a31cd80ce2404c3529d2799414dfd149081c940bf62666be0c12f
    Target SHA-256: 7bc831a7f7fe6fc56cdef0a559f21544158494560d549e496a955b123aab2b5c
    Public package SHA-256: b57e57ae622b557d9f07d7dff05aba536738257ac2e54586d5e71037c8a2a7d7

## Definitions and assumptions

    definitions: Continuants: $P_0=1$, $P_1=x$, $P_{k+2}=xP_{k+1}-q_kP_k$ in $\mathbb R[x]$. For a variation $\dot q_k$ of the parameters, the variation $\dot P_k$ is defined by $\dot P_0=\dot P_1=0$, $\dot P_{k+2}=x\dot P_{k+1}-\dot q_kP_k-q_k\dot P_k$ (the derivative of the recurrence).
    
    domains: $m\in\mathbb N$; parameters $q_k\in\mathbb R$ and variations $\dot q_k\in\mathbb R$ for $k\in\mathbb N$.
    
    quantifiers: For all $m$, all real sequences $q,\dot q$: hypotheses imply $\dot q_k=0$ for every $k<m$.
    
    assumptions: $q_k\ne0$ for $0\le k\le m-1$; $\dot P_m=0$ and $\dot P_{m+1}=0$ as polynomials.
    
    boundaries: $m=0$: vacuous conclusion (nothing to prove, as the source says). Only $q_0,\dots,q_{m-1}$ are constrained; later parameters are irrelevant.
    
    nonvacuity: Hypotheses hold e.g. with all $q_k=1$ and all $\dot q_k=0$; the content is the converse direction for arbitrary $\dot q$ (verify.py checks the branch differential through order ten).
    
    prerequisites: Monicity of $P_k$ and $\deg\dot P_m\le m-2$, by induction from the recurrences.
