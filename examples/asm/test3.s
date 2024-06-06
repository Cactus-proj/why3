#@ use int.Int
#@ use mach.asm.X86

    .text
    .globl  main

main:
        xorq    %rax, %rax
        xorq    %rbx, %rbx
        xorq    %rcx, %rcx
#@ assert rbx[32:] = rax[32:]
        movq    $1,   %rcx
        movq    $1,   %rax
        inc     %rax
        inc     %rax
        sub     $2, %rax
#@ assert rcx[16:] = rax[16:]
        inc     %rbx
        inc     %rbx
        inc     %rax
#@ assert rbx[8:] = rax[8:]
        xorq    %rbx, %rbx
        xorq    %rcx, %rcx
        xorq    %rax, %rax
        inc     %rbx
#@ assert rax[16:8] = rcx[8:]
#@ assert rbx = 1 /\ rcx = 0
#@ assert rbx[16:8] = rcx[16:8]
# demande une interprétation `bv` de `inc_r`
        ret
