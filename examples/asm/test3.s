#@ use int.Int
#@ use mach.asm.X86

    .text
    .globl  main

main:
        xorq    %rax, %rax
        xorq    %rbx, %rbx
        xorq    %rcx, %rcx
#@ assert rbx[31:] = rax[31:]
        movq    $1,   %rcx
        movq    $1,   %rax
        inc     %rax
        inc     %rax
        sub     $2, %rax
#@ assert rcx[15:] = rax[15:]
        inc     %rbx
        inc     %rbx
        inc     %rax
#@ assert rbx[7:] = rax[7:]
        xorq    %rbx, %rbx
        xorq    %rcx, %rcx
        xorq    %rax, %rax
        inc     %rbx
#@ assert rax[15:8] = rcx[7:]
#@ assert rbx = 1 /\ rcx = 0
#@ assert rbx[15:8] = rcx[15:8]
# demande une interprétation `bv` de `inc_r`
        ret
